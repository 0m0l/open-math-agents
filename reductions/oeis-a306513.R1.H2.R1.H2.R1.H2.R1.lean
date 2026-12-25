import OMAReductions.R_oeis_a306513_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306513.R1.H2.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a306513_R1_H2_R1_H2_R1_H2_R1

private theorem exists_601 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 601 := by
  refine ⟨3, 1201, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1201)]
private theorem exists_602 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 602 := by
  refine ⟨5, 1201, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1201)]
private theorem exists_603 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 603 := by
  refine ⟨7, 1201, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1201)]
private theorem exists_604 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 604 := by
  refine ⟨17, 1193, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 1193)]
private theorem exists_605 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 605 := by
  refine ⟨11, 1201, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1201)]
private theorem exists_606 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 606 := by
  refine ⟨13, 1201, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1201)]
private theorem exists_607 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 607 := by
  refine ⟨3, 1213, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1213)]
private theorem exists_608 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 608 := by
  refine ⟨5, 1213, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1213)]
private theorem exists_609 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 609 := by
  refine ⟨3, 1217, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1217)]
private theorem exists_610 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 610 := by
  refine ⟨5, 1217, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1217)]
private theorem exists_611 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 611 := by
  refine ⟨7, 1217, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1217)]
private theorem exists_612 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 612 := by
  refine ⟨3, 1223, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1223)]
private theorem exists_613 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 613 := by
  refine ⟨5, 1223, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1223)]
private theorem exists_614 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 614 := by
  refine ⟨7, 1223, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1223)]
private theorem exists_615 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 615 := by
  refine ⟨3, 1229, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1229)]
private theorem exists_616 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 616 := by
  refine ⟨3, 1231, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1231)]
private theorem exists_617 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 617 := by
  refine ⟨5, 1231, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1231)]
private theorem exists_618 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 618 := by
  refine ⟨7, 1231, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1231)]
private theorem exists_619 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 619 := by
  refine ⟨3, 1237, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1237)]
private theorem exists_620 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 620 := by
  refine ⟨5, 1237, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1237)]
private theorem exists_621 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 621 := by
  refine ⟨7, 1237, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1237)]
private theorem exists_622 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 622 := by
  refine ⟨17, 1229, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 1229)]
private theorem exists_623 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 623 := by
  refine ⟨11, 1237, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1237)]
private theorem exists_624 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 624 := by
  refine ⟨13, 1237, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1237)]
private theorem exists_625 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 625 := by
  refine ⟨3, 1249, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1249)]
private theorem exists_626 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 626 := by
  refine ⟨5, 1249, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1249)]
private theorem exists_627 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 627 := by
  refine ⟨7, 1249, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1249)]
private theorem exists_628 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 628 := by
  refine ⟨29, 1229, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 29), Nat.totient_prime (by norm_num : Nat.Prime 1229)]
private theorem exists_629 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 629 := by
  refine ⟨11, 1249, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1249)]
private theorem exists_630 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 630 := by
  refine ⟨3, 1259, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1259)]
private theorem exists_631 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 631 := by
  refine ⟨5, 1259, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1259)]
private theorem exists_632 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 632 := by
  refine ⟨7, 1259, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1259)]
private theorem exists_633 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 633 := by
  refine ⟨19, 1249, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 1249)]
private theorem exists_634 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 634 := by
  refine ⟨11, 1259, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1259)]
private theorem exists_635 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 635 := by
  refine ⟨13, 1259, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1259)]
private theorem exists_636 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 636 := by
  refine ⟨37, 1237, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 37), Nat.totient_prime (by norm_num : Nat.Prime 1237)]
private theorem exists_637 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 637 := by
  refine ⟨17, 1259, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 1259)]
private theorem exists_638 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 638 := by
  refine ⟨19, 1259, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 1259)]
private theorem exists_639 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 639 := by
  refine ⟨3, 1277, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1277)]
private theorem exists_640 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 640 := by
  refine ⟨3, 1279, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1279)]
private theorem exists_641 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 641 := by
  refine ⟨5, 1279, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1279)]
private theorem exists_642 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 642 := by
  refine ⟨3, 1283, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1283)]
private theorem exists_643 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 643 := by
  refine ⟨5, 1283, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1283)]
private theorem exists_644 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 644 := by
  refine ⟨7, 1283, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1283)]
private theorem exists_645 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 645 := by
  refine ⟨3, 1289, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1289)]
private theorem exists_646 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 646 := by
  refine ⟨3, 1291, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1291)]
private theorem exists_647 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 647 := by
  refine ⟨5, 1291, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1291)]
private theorem exists_648 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 648 := by
  refine ⟨7, 1291, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1291)]
private theorem exists_649 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 649 := by
  refine ⟨3, 1297, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1297)]
private theorem exists_650 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 650 := by
  refine ⟨5, 1297, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1297)]
private theorem exists_651 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 651 := by
  refine ⟨3, 1301, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1301)]
private theorem exists_652 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 652 := by
  refine ⟨3, 1303, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1303)]
private theorem exists_653 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 653 := by
  refine ⟨5, 1303, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1303)]
private theorem exists_654 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 654 := by
  refine ⟨3, 1307, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1307)]
private theorem exists_655 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 655 := by
  refine ⟨5, 1307, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1307)]
private theorem exists_656 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 656 := by
  refine ⟨7, 1307, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1307)]
private theorem exists_657 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 657 := by
  refine ⟨13, 1303, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1303)]
private theorem exists_658 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 658 := by
  refine ⟨11, 1307, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1307)]
private theorem exists_659 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 659 := by
  refine ⟨13, 1307, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1307)]
private theorem exists_660 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 660 := by
  refine ⟨3, 1319, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1319)]
private theorem exists_661 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 661 := by
  refine ⟨3, 1321, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1321)]
private theorem exists_662 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 662 := by
  refine ⟨5, 1321, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1321)]
private theorem exists_663 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 663 := by
  refine ⟨7, 1321, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1321)]
private theorem exists_664 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 664 := by
  refine ⟨3, 1327, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1327)]
private theorem exists_665 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 665 := by
  refine ⟨5, 1327, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1327)]
private theorem exists_666 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 666 := by
  refine ⟨7, 1327, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1327)]
private theorem exists_667 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 667 := by
  refine ⟨17, 1319, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 1319)]
private theorem exists_668 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 668 := by
  refine ⟨11, 1327, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1327)]
private theorem exists_669 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 669 := by
  refine ⟨13, 1327, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1327)]
private theorem exists_670 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 670 := by
  refine ⟨23, 1319, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 23), Nat.totient_prime (by norm_num : Nat.Prime 1319)]
private theorem exists_671 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 671 := by
  refine ⟨17, 1327, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 1327)]
private theorem exists_672 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 672 := by
  refine ⟨19, 1327, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 1327)]
private theorem exists_673 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 673 := by
  refine ⟨29, 1319, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 29), Nat.totient_prime (by norm_num : Nat.Prime 1319)]
private theorem exists_674 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 674 := by
  refine ⟨23, 1327, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 23), Nat.totient_prime (by norm_num : Nat.Prime 1327)]
private theorem exists_675 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 675 := by
  refine ⟨31, 1321, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 31), Nat.totient_prime (by norm_num : Nat.Prime 1321)]
private theorem exists_676 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 676 := by
  refine ⟨47, 1307, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 47), Nat.totient_prime (by norm_num : Nat.Prime 1307)]
private theorem exists_677 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 677 := by
  refine ⟨29, 1327, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 29), Nat.totient_prime (by norm_num : Nat.Prime 1327)]
private theorem exists_678 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 678 := by
  refine ⟨31, 1327, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 31), Nat.totient_prime (by norm_num : Nat.Prime 1327)]
private theorem exists_679 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 679 := by
  refine ⟨41, 1319, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 41), Nat.totient_prime (by norm_num : Nat.Prime 1319)]
private theorem exists_680 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 680 := by
  refine ⟨41, 1321, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 41), Nat.totient_prime (by norm_num : Nat.Prime 1321)]
private theorem exists_681 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 681 := by
  refine ⟨3, 1361, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1361)]
private theorem exists_682 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 682 := by
  refine ⟨5, 1361, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1361)]
private theorem exists_683 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 683 := by
  refine ⟨7, 1361, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1361)]
private theorem exists_684 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 684 := by
  refine ⟨3, 1367, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1367)]
private theorem exists_685 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 685 := by
  refine ⟨5, 1367, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1367)]
private theorem exists_686 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 686 := by
  refine ⟨7, 1367, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1367)]
private theorem exists_687 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 687 := by
  refine ⟨3, 1373, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1373)]
private theorem exists_688 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 688 := by
  refine ⟨5, 1373, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1373)]
private theorem exists_689 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 689 := by
  refine ⟨7, 1373, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1373)]
private theorem exists_690 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 690 := by
  refine ⟨61, 1321, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 61), Nat.totient_prime (by norm_num : Nat.Prime 1321)]
private theorem exists_691 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 691 := by
  refine ⟨3, 1381, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1381)]
private theorem exists_692 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 692 := by
  refine ⟨5, 1381, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1381)]
private theorem exists_693 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 693 := by
  refine ⟨7, 1381, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1381)]
private theorem exists_694 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 694 := by
  refine ⟨17, 1373, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 1373)]
private theorem exists_695 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 695 := by
  refine ⟨11, 1381, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1381)]
private theorem exists_696 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 696 := by
  refine ⟨13, 1381, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1381)]
private theorem exists_697 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 697 := by
  refine ⟨23, 1373, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 23), Nat.totient_prime (by norm_num : Nat.Prime 1373)]
private theorem exists_698 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 698 := by
  refine ⟨17, 1381, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 1381)]
private theorem exists_699 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 699 := by
  refine ⟨19, 1381, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 1381)]
private theorem exists_700 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 700 := by
  refine ⟨3, 1399, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1399)]
private theorem exists_701 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 701 := by
  refine ⟨5, 1399, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1399)]
private theorem exists_702 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 702 := by
  refine ⟨7, 1399, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1399)]
private theorem exists_703 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 703 := by
  refine ⟨41, 1367, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 41), Nat.totient_prime (by norm_num : Nat.Prime 1367)]
private theorem exists_704 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 704 := by
  refine ⟨11, 1399, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1399)]
private theorem exists_705 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 705 := by
  refine ⟨3, 1409, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1409)]
private theorem exists_706 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 706 := by
  refine ⟨5, 1409, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1409)]
private theorem exists_707 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 707 := by
  refine ⟨7, 1409, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1409)]
private theorem exists_708 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 708 := by
  refine ⟨19, 1399, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 1399)]
private theorem exists_709 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 709 := by
  refine ⟨11, 1409, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1409)]
private theorem exists_710 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 710 := by
  refine ⟨13, 1409, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1409)]
private theorem exists_711 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 711 := by
  refine ⟨43, 1381, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 43), Nat.totient_prime (by norm_num : Nat.Prime 1381)]
private theorem exists_712 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 712 := by
  refine ⟨3, 1423, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1423)]
private theorem exists_713 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 713 := by
  refine ⟨5, 1423, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1423)]
private theorem exists_714 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 714 := by
  refine ⟨3, 1427, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1427)]
private theorem exists_715 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 715 := by
  refine ⟨3, 1429, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1429)]
private theorem exists_716 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 716 := by
  refine ⟨5, 1429, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1429)]
private theorem exists_717 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 717 := by
  refine ⟨3, 1433, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1433)]
private theorem exists_718 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 718 := by
  refine ⟨5, 1433, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1433)]
private theorem exists_719 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 719 := by
  refine ⟨7, 1433, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1433)]
private theorem exists_720 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 720 := by
  refine ⟨3, 1439, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1439)]
private theorem exists_721 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 721 := by
  refine ⟨5, 1439, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1439)]
private theorem exists_722 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 722 := by
  refine ⟨7, 1439, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1439)]
private theorem exists_723 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 723 := by
  refine ⟨19, 1429, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 1429)]
private theorem exists_724 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 724 := by
  refine ⟨3, 1447, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1447)]
private theorem exists_725 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 725 := by
  refine ⟨5, 1447, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1447)]
private theorem exists_726 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 726 := by
  refine ⟨3, 1451, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1451)]
private theorem exists_727 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 727 := by
  refine ⟨3, 1453, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1453)]
private theorem exists_728 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 728 := by
  refine ⟨5, 1453, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1453)]
private theorem exists_729 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 729 := by
  refine ⟨7, 1453, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1453)]
private theorem exists_730 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 730 := by
  refine ⟨3, 1459, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1459)]
private theorem exists_731 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 731 := by
  refine ⟨5, 1459, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1459)]
private theorem exists_732 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 732 := by
  refine ⟨7, 1459, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1459)]
private theorem exists_733 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 733 := by
  refine ⟨17, 1451, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 1451)]
private theorem exists_734 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 734 := by
  refine ⟨11, 1459, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1459)]
private theorem exists_735 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 735 := by
  refine ⟨13, 1459, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 1459)]
private theorem exists_736 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 736 := by
  refine ⟨3, 1471, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1471)]
private theorem exists_737 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 737 := by
  refine ⟨5, 1471, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1471)]
private theorem exists_738 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 738 := by
  refine ⟨7, 1471, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1471)]
private theorem exists_739 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 739 := by
  refine ⟨29, 1451, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 29), Nat.totient_prime (by norm_num : Nat.Prime 1451)]
private theorem exists_740 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 740 := by
  refine ⟨11, 1471, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 1471)]
private theorem exists_741 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 741 := by
  refine ⟨3, 1481, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1481)]
private theorem exists_742 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 742 := by
  refine ⟨3, 1483, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1483)]
private theorem exists_743 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 743 := by
  refine ⟨5, 1483, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1483)]
private theorem exists_744 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 744 := by
  refine ⟨3, 1487, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1487)]
private theorem exists_745 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 745 := by
  refine ⟨3, 1489, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1489)]
private theorem exists_746 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 746 := by
  refine ⟨5, 1489, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1489)]
private theorem exists_747 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 747 := by
  refine ⟨3, 1493, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1493)]
private theorem exists_748 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 748 := by
  refine ⟨5, 1493, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 1493)]
private theorem exists_749 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 749 := by
  refine ⟨7, 1493, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 1493)]
private theorem exists_750 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 750 := by
  refine ⟨3, 1499, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 1499)]

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_601
  · exact exists_602
  · exact exists_603
  · exact exists_604
  · exact exists_605
  · exact exists_606
  · exact exists_607
  · exact exists_608
  · exact exists_609
  · exact exists_610
  · exact exists_611
  · exact exists_612
  · exact exists_613
  · exact exists_614
  · exact exists_615
  · exact exists_616
  · exact exists_617
  · exact exists_618
  · exact exists_619
  · exact exists_620
  · exact exists_621
  · exact exists_622
  · exact exists_623
  · exact exists_624
  · exact exists_625
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_626
  · exact exists_627
  · exact exists_628
  · exact exists_629
  · exact exists_630
  · exact exists_631
  · exact exists_632
  · exact exists_633
  · exact exists_634
  · exact exists_635
  · exact exists_636
  · exact exists_637
  · exact exists_638
  · exact exists_639
  · exact exists_640
  · exact exists_641
  · exact exists_642
  · exact exists_643
  · exact exists_644
  · exact exists_645
  · exact exists_646
  · exact exists_647
  · exact exists_648
  · exact exists_649
  · exact exists_650
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_651
  · exact exists_652
  · exact exists_653
  · exact exists_654
  · exact exists_655
  · exact exists_656
  · exact exists_657
  · exact exists_658
  · exact exists_659
  · exact exists_660
  · exact exists_661
  · exact exists_662
  · exact exists_663
  · exact exists_664
  · exact exists_665
  · exact exists_666
  · exact exists_667
  · exact exists_668
  · exact exists_669
  · exact exists_670
  · exact exists_671
  · exact exists_672
  · exact exists_673
  · exact exists_674
  · exact exists_675
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_676
  · exact exists_677
  · exact exists_678
  · exact exists_679
  · exact exists_680
  · exact exists_681
  · exact exists_682
  · exact exists_683
  · exact exists_684
  · exact exists_685
  · exact exists_686
  · exact exists_687
  · exact exists_688
  · exact exists_689
  · exact exists_690
  · exact exists_691
  · exact exists_692
  · exact exists_693
  · exact exists_694
  · exact exists_695
  · exact exists_696
  · exact exists_697
  · exact exists_698
  · exact exists_699
  · exact exists_700
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_701
  · exact exists_702
  · exact exists_703
  · exact exists_704
  · exact exists_705
  · exact exists_706
  · exact exists_707
  · exact exists_708
  · exact exists_709
  · exact exists_710
  · exact exists_711
  · exact exists_712
  · exact exists_713
  · exact exists_714
  · exact exists_715
  · exact exists_716
  · exact exists_717
  · exact exists_718
  · exact exists_719
  · exact exists_720
  · exact exists_721
  · exact exists_722
  · exact exists_723
  · exact exists_724
  · exact exists_725
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact exists_726
  · exact exists_727
  · exact exists_728
  · exact exists_729
  · exact exists_730
  · exact exists_731
  · exact exists_732
  · exact exists_733
  · exact exists_734
  · exact exists_735
  · exact exists_736
  · exact exists_737
  · exact exists_738
  · exact exists_739
  · exact exists_740
  · exact exists_741
  · exact exists_742
  · exact exists_743
  · exact exists_744
  · exact exists_745
  · exact exists_746
  · exact exists_747
  · exact exists_748
  · exact exists_749
  · exact exists_750

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n hlo (Nat.lt_succ_iff.mp h626)
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651)
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676)
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701)
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726)
  exact block_726_750 n h726 hN

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n

def H2 : Prop := ∀ n : ℕ, 750 < n → ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a306513_R1_H2_R1_H2_R1_H2_R1
