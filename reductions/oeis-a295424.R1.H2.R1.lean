import OMAReductions.R_oeis_a295424_R1
import Mathlib

/-
  Every even n with 600 < n ≤ 750 is p + q for primes p, q with p a twin prime.
  The leftover is every even n > 750.
-/

namespace OMA.R_oeis_a295424_R1_H2_R1

private theorem exists_601 (he : Even 601) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 601 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_602 (he : Even 602) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 602 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨3, 599, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_603 (he : Even 603) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 603 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_604 (he : Even 604) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 604 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨3, 601, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_605 (he : Even 605) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 605 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_606 (he : Even 606) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 606 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨5, 601, by norm_num, by norm_num, by norm_num, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_607 (he : Even 607) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 607 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_608 (he : Even 608) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 608 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨7, 601, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_609 (he : Even 609) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 609 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_610 (he : Even 610) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 610 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨3, 607, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_611 (he : Even 611) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 611 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_612 (he : Even 612) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 612 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨5, 607, by norm_num, by norm_num, by norm_num, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_613 (he : Even 613) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 613 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_614 (he : Even 614) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 614 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨7, 607, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_615 (he : Even 615) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 615 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_616 (he : Even 616) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 616 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨3, 613, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_617 (he : Even 617) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 617 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_618 (he : Even 618) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 618 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨5, 613, by norm_num, by norm_num, by norm_num, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_619 (he : Even 619) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 619 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_620 (he : Even 620) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 620 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨3, 617, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_621 (he : Even 621) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 621 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_622 (he : Even 622) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 622 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨3, 619, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_623 (he : Even 623) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 623 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_624 (he : Even 624) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 624 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨5, 619, by norm_num, by norm_num, by norm_num, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_625 (he : Even 625) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 625 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_626 (he : Even 626) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 626 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨7, 619, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_627 (he : Even 627) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 627 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_628 (he : Even 628) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 628 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨11, 617, by norm_num, by norm_num, by norm_num, 13, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_629 (he : Even 629) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 629 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_630 (he : Even 630) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 630 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨11, 619, by norm_num, by norm_num, by norm_num, 13, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_631 (he : Even 631) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 631 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_632 (he : Even 632) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 632 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨13, 619, by norm_num, by norm_num, by norm_num, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_633 (he : Even 633) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 633 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_634 (he : Even 634) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 634 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨3, 631, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_635 (he : Even 635) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 635 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_636 (he : Even 636) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 636 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨5, 631, by norm_num, by norm_num, by norm_num, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_637 (he : Even 637) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 637 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_638 (he : Even 638) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 638 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨7, 631, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_639 (he : Even 639) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 639 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_640 (he : Even 640) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 640 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨41, 599, by norm_num, by norm_num, by norm_num, 43, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_641 (he : Even 641) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 641 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_642 (he : Even 642) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 642 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨11, 631, by norm_num, by norm_num, by norm_num, 13, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_643 (he : Even 643) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 643 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_644 (he : Even 644) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 644 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨3, 641, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_645 (he : Even 645) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 645 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_646 (he : Even 646) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 646 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨3, 643, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_647 (he : Even 647) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 647 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_648 (he : Even 648) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 648 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨5, 643, by norm_num, by norm_num, by norm_num, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_649 (he : Even 649) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 649 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_650 (he : Even 650) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 650 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨3, 647, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_651 (he : Even 651) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 651 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_652 (he : Even 652) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 652 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨5, 647, by norm_num, by norm_num, by norm_num, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_653 (he : Even 653) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 653 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_654 (he : Even 654) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 654 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨7, 647, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_655 (he : Even 655) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 655 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_656 (he : Even 656) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 656 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨3, 653, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_657 (he : Even 657) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 657 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_658 (he : Even 658) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 658 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨5, 653, by norm_num, by norm_num, by norm_num, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_659 (he : Even 659) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 659 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_660 (he : Even 660) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 660 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨7, 653, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_661 (he : Even 661) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 661 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_662 (he : Even 662) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 662 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨3, 659, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_663 (he : Even 663) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 663 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_664 (he : Even 664) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 664 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨3, 661, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_665 (he : Even 665) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 665 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_666 (he : Even 666) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 666 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨5, 661, by norm_num, by norm_num, by norm_num, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_667 (he : Even 667) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 667 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_668 (he : Even 668) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 668 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨7, 661, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_669 (he : Even 669) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 669 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_670 (he : Even 670) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 670 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨11, 659, by norm_num, by norm_num, by norm_num, 13, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_671 (he : Even 671) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 671 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_672 (he : Even 672) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 672 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨11, 661, by norm_num, by norm_num, by norm_num, 13, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_673 (he : Even 673) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 673 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_674 (he : Even 674) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 674 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨13, 661, by norm_num, by norm_num, by norm_num, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_675 (he : Even 675) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 675 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_676 (he : Even 676) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 676 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨3, 673, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_677 (he : Even 677) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 677 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_678 (he : Even 678) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 678 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨5, 673, by norm_num, by norm_num, by norm_num, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_679 (he : Even 679) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 679 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_680 (he : Even 680) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 680 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨3, 677, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_681 (he : Even 681) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 681 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_682 (he : Even 682) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 682 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨5, 677, by norm_num, by norm_num, by norm_num, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_683 (he : Even 683) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 683 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_684 (he : Even 684) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 684 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨7, 677, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_685 (he : Even 685) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 685 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_686 (he : Even 686) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 686 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨3, 683, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_687 (he : Even 687) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 687 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_688 (he : Even 688) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 688 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨5, 683, by norm_num, by norm_num, by norm_num, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_689 (he : Even 689) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 689 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_690 (he : Even 690) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 690 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨7, 683, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_691 (he : Even 691) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 691 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_692 (he : Even 692) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 692 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨19, 673, by norm_num, by norm_num, by norm_num, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_693 (he : Even 693) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 693 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_694 (he : Even 694) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 694 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨3, 691, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_695 (he : Even 695) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 695 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_696 (he : Even 696) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 696 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨5, 691, by norm_num, by norm_num, by norm_num, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_697 (he : Even 697) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 697 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_698 (he : Even 698) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 698 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨7, 691, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_699 (he : Even 699) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 699 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_700 (he : Even 700) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 700 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨17, 683, by norm_num, by norm_num, by norm_num, 19, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_701 (he : Even 701) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 701 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_702 (he : Even 702) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 702 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨11, 691, by norm_num, by norm_num, by norm_num, 13, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_703 (he : Even 703) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 703 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_704 (he : Even 704) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 704 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨3, 701, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_705 (he : Even 705) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 705 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_706 (he : Even 706) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 706 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨5, 701, by norm_num, by norm_num, by norm_num, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_707 (he : Even 707) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 707 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_708 (he : Even 708) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 708 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨7, 701, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_709 (he : Even 709) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 709 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_710 (he : Even 710) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 710 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨19, 691, by norm_num, by norm_num, by norm_num, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_711 (he : Even 711) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 711 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_712 (he : Even 712) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 712 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨3, 709, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_713 (he : Even 713) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 713 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_714 (he : Even 714) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 714 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨5, 709, by norm_num, by norm_num, by norm_num, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_715 (he : Even 715) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 715 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_716 (he : Even 716) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 716 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨7, 709, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_717 (he : Even 717) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 717 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_718 (he : Even 718) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 718 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨17, 701, by norm_num, by norm_num, by norm_num, 19, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_719 (he : Even 719) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 719 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_720 (he : Even 720) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 720 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨11, 709, by norm_num, by norm_num, by norm_num, 13, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_721 (he : Even 721) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 721 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_722 (he : Even 722) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 722 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨3, 719, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_723 (he : Even 723) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 723 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_724 (he : Even 724) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 724 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨5, 719, by norm_num, by norm_num, by norm_num, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_725 (he : Even 725) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 725 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_726 (he : Even 726) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 726 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨7, 719, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_727 (he : Even 727) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 727 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_728 (he : Even 728) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 728 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨19, 709, by norm_num, by norm_num, by norm_num, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_729 (he : Even 729) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 729 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_730 (he : Even 730) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 730 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨3, 727, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_731 (he : Even 731) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 731 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_732 (he : Even 732) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 732 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨5, 727, by norm_num, by norm_num, by norm_num, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_733 (he : Even 733) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 733 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_734 (he : Even 734) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 734 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨7, 727, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_735 (he : Even 735) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 735 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_736 (he : Even 736) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 736 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨3, 733, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_737 (he : Even 737) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 737 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_738 (he : Even 738) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 738 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨5, 733, by norm_num, by norm_num, by norm_num, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_739 (he : Even 739) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 739 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_740 (he : Even 740) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 740 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨7, 733, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_741 (he : Even 741) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 741 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_742 (he : Even 742) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 742 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨3, 739, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_743 (he : Even 743) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 743 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_744 (he : Even 744) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 744 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨5, 739, by norm_num, by norm_num, by norm_num, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_745 (he : Even 745) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 745 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_746 (he : Even 746) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 746 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨3, 743, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_747 (he : Even 747) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 747 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_748 (he : Even 748) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 748 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨5, 743, by norm_num, by norm_num, by norm_num, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_749 (he : Even 749) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 749 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  absurd he (by decide)
private theorem exists_750 (he : Even 750) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 750 ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) :=
  ⟨7, 743, by norm_num, by norm_num, by norm_num, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_block_601_620 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 620) (he : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) := by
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
private theorem exists_block_621_640 (n : ℕ) (hlo : 621 ≤ n) (hhi : n ≤ 640) (he : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) := by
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
private theorem exists_block_641_660 (n : ℕ) (hlo : 641 ≤ n) (hhi : n ≤ 660) (he : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) := by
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
private theorem exists_block_661_680 (n : ℕ) (hlo : 661 ≤ n) (hhi : n ≤ 680) (he : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) := by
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
private theorem exists_block_681_700 (n : ℕ) (hlo : 681 ≤ n) (hhi : n ≤ 700) (he : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) := by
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
private theorem exists_block_701_720 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 720) (he : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) := by
  interval_cases n
  · exact exists_701 he
  · exact exists_702 he
  · exact exists_703 he
  · exact exists_704 he
  · exact exists_705 he
  · exact exists_706 he
  · exact exists_707 he
  · exact exists_708 he
  · exact exists_709 he
  · exact exists_710 he
  · exact exists_711 he
  · exact exists_712 he
  · exact exists_713 he
  · exact exists_714 he
  · exact exists_715 he
  · exact exists_716 he
  · exact exists_717 he
  · exact exists_718 he
  · exact exists_719 he
  · exact exists_720 he
private theorem exists_block_721_740 (n : ℕ) (hlo : 721 ≤ n) (hhi : n ≤ 740) (he : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) := by
  interval_cases n
  · exact exists_721 he
  · exact exists_722 he
  · exact exists_723 he
  · exact exists_724 he
  · exact exists_725 he
  · exact exists_726 he
  · exact exists_727 he
  · exact exists_728 he
  · exact exists_729 he
  · exact exists_730 he
  · exact exists_731 he
  · exact exists_732 he
  · exact exists_733 he
  · exact exists_734 he
  · exact exists_735 he
  · exact exists_736 he
  · exact exists_737 he
  · exact exists_738 he
  · exact exists_739 he
  · exact exists_740 he
private theorem exists_block_741_750 (n : ℕ) (hlo : 741 ≤ n) (hhi : n ≤ 750) (he : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) := by
  interval_cases n
  · exact exists_741 he
  · exact exists_742 he
  · exact exists_743 he
  · exact exists_744 he
  · exact exists_745 he
  · exact exists_746 he
  · exact exists_747 he
  · exact exists_748 he
  · exact exists_749 he
  · exact exists_750 he

private theorem exists_of_range (n : ℕ) (hn : 600 < n) (hN : n ≤ 750) (he : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r) := by
  rcases Nat.lt_or_ge n 621 with h621 | h621
  · exact exists_block_601_620 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h621) he
  rcases Nat.lt_or_ge n 641 with h641 | h641
  · exact exists_block_621_640 n h621 (Nat.lt_succ_iff.mp h641) he
  rcases Nat.lt_or_ge n 661 with h661 | h661
  · exact exists_block_641_660 n h641 (Nat.lt_succ_iff.mp h661) he
  rcases Nat.lt_or_ge n 681 with h681 | h681
  · exact exists_block_661_680 n h661 (Nat.lt_succ_iff.mp h681) he
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact exists_block_681_700 n h681 (Nat.lt_succ_iff.mp h701) he
  rcases Nat.lt_or_ge n 721 with h721 | h721
  · exact exists_block_701_720 n h701 (Nat.lt_succ_iff.mp h721) he
  rcases Nat.lt_or_ge n 741 with h741 | h741
  · exact exists_block_721_740 n h721 (Nat.lt_succ_iff.mp h741) he
  exact exists_block_741_750 n h741 hN he

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 750 → Even n → 4 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r)

def H2 : Prop :=
  ∀ n : ℕ, 750 < n → Even n → 4 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n ∧ ∃ r : ℕ, r.Prime ∧ (r + 2 = p ∨ p + 2 = r)

theorem H1_holds : H1 := by
  intro n hn hN he _
  exact exists_of_range n hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a295424_R1.H2 := by
  intro h1 h2 n hn he h4
  rcases Nat.lt_or_ge 750 n with h | h
  · exact h2 n h he h4
  · exact h1 n hn h he h4

end OMA.R_oeis_a295424_R1_H2_R1
