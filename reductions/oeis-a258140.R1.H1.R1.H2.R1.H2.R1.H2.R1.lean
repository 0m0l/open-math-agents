import OMAReductions.R_oeis_a258140_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a258140.R1.H1.R1.H2.R1.H2.R1 at n = 720 (cases in [571, 720]). -/

namespace OMA.R_oeis_a258140_R1_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_571 (hnex : 571 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 571 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 3307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 (hnex : 572 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 572 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 3313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 (hnex : 573 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 573 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 3391, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 (hnex : 574 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 574 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨23, 2917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 (hnex : 575 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 575 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 3331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 (hnex : 576 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 576 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 (hnex : 577 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 577 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 3343, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 (hnex : 578 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 578 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3461, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 (hnex : 579 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 579 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3467, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 (hnex : 580 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 580 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 (hnex : 581 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 581 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3463, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 (hnex : 582 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 582 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 (hnex : 583 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 583 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3491, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 (hnex : 584 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 584 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 3457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 (hnex : 585 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 585 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 3463, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 (hnex : 586 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 586 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 3469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 (hnex : 587 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 587 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 (hnex : 588 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 588 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 3361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 (hnex : 589 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 589 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 (hnex : 590 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 590 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3533, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 (hnex : 591 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 591 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 (hnex : 592 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 592 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3529, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 (hnex : 593 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 593 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 3511, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 (hnex : 594 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 594 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 (hnex : 595 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 595 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 (hnex : 596 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 596 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 3529, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 (hnex : 597 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 597 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3559, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 (hnex : 598 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 598 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 (hnex : 599 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 599 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 (hnex : 600 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 600 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 (hnex : 601 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 601 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3583, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 (hnex : 602 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 602 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 3253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 (hnex : 603 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 603 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 3571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 (hnex : 604 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 604 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 (hnex : 605 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 605 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3623, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 (hnex : 606 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 606 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 (hnex : 607 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 607 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨29, 2803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 (hnex : 608 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 608 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 3529, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 (hnex : 609 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 609 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 (hnex : 610 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 610 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 (hnex : 611 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 611 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 (hnex : 612 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 612 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 3313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 (hnex : 613 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 613 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3671, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 (hnex : 614 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 614 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3677, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 (hnex : 615 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 615 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 3643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 (hnex : 616 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 616 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3673, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 (hnex : 617 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 617 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 3583, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 (hnex : 618 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 618 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 (hnex : 619 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 619 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 (hnex : 620 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 620 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3697, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 (hnex : 621 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 621 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3719, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 (hnex : 622 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 622 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 (hnex : 623 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 623 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 3691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 (hnex : 624 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 624 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 3697, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 (hnex : 625 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 625 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3727, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 (hnex : 626 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 626 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 (hnex : 627 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 627 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3739, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 (hnex : 628 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 628 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 (hnex : 629 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 629 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 (hnex : 630 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 630 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 3733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 (hnex : 631 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 631 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3779, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 (hnex : 632 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 632 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3769, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 (hnex : 633 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 633 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 3631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 (hnex : 634 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 634 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 (hnex : 635 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 635 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 (hnex : 636 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 636 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3793, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 (hnex : 637 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 637 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 3463, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 (hnex : 638 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 638 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 (hnex : 639 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 639 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨17, 3547, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 (hnex : 640 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 640 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3833, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 (hnex : 641 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 641 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3823, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 (hnex : 642 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 642 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 3733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 (hnex : 643 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 643 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3851, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 (hnex : 644 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 644 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 3697, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 (hnex : 645 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 645 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3863, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 (hnex : 646 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 646 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 (hnex : 647 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 647 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨41, 2203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 (hnex : 648 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 648 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3881, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 (hnex : 649 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 649 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 3847, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 (hnex : 650 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 650 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3877, by norm_num, by norm_num, by norm_num⟩
private theorem exists_651 (hnex : 651 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 651 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 3739, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 (hnex : 652 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 652 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3889, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 (hnex : 653 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 653 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 (hnex : 654 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 654 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 (hnex : 655 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 655 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3923, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 (hnex : 656 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 656 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3929, by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 (hnex : 657 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 657 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 (hnex : 658 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 658 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨29, 3109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 (hnex : 659 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 659 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3947, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 (hnex : 660 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 660 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 3793, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 (hnex : 661 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 661 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3943, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 (hnex : 662 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 662 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 3853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 (hnex : 663 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 663 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 3931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 (hnex : 664 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 664 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨17, 3697, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 (hnex : 665 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 665 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 3967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 (hnex : 666 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 666 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 3989, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 (hnex : 667 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 667 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 3643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_668 (hnex : 668 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 668 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 (hnex : 669 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 669 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 (hnex : 670 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 670 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 (hnex : 671 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 671 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 (hnex : 672 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 672 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 3673, by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 (hnex : 673 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 673 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 3919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 (hnex : 674 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 674 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 (hnex : 675 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 675 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_676 (hnex : 676 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 676 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 (hnex : 677 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 677 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 3943, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 (hnex : 678 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 678 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 4021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 (hnex : 679 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 679 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_680 (hnex : 680 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 680 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4073, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 (hnex : 681 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 681 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4079, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 (hnex : 682 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 682 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 3733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 (hnex : 683 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 683 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 (hnex : 684 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 684 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 4057, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 (hnex : 685 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 685 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 3943, by norm_num, by norm_num, by norm_num⟩
private theorem exists_686 (hnex : 686 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 686 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 (hnex : 687 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 687 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_688 (hnex : 688 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 688 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 3769, by norm_num, by norm_num, by norm_num⟩
private theorem exists_689 (hnex : 689 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 689 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4127, by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 (hnex : 690 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 690 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 (hnex : 691 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 691 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 (hnex : 692 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 692 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 (hnex : 693 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 693 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 4111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_694 (hnex : 694 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 694 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 (hnex : 695 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 695 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 4051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_696 (hnex : 696 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 696 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 (hnex : 697 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 697 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4159, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 (hnex : 698 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 698 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 4021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 (hnex : 699 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 699 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨13, 4027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_700 (hnex : 700 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 700 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_701 (hnex : 701 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 701 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 4159, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 (hnex : 702 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 702 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 4093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_703 (hnex : 703 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 703 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4211, by norm_num, by norm_num, by norm_num⟩
private theorem exists_704 (hnex : 704 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 704 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_705 (hnex : 705 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 705 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 4111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_706 (hnex : 706 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 706 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 (hnex : 707 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 707 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4219, by norm_num, by norm_num, by norm_num⟩
private theorem exists_708 (hnex : 708 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 708 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 (hnex : 709 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 709 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_710 (hnex : 710 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 710 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_711 (hnex : 711 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 711 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_712 (hnex : 712 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 712 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨11, 4153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_713 (hnex : 713 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 713 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_714 (hnex : 714 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 714 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_715 (hnex : 715 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 715 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_716 (hnex : 716 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 716 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨3, 4289, by norm_num, by norm_num, by norm_num⟩
private theorem exists_717 (hnex : 717 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 717 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨19, 3943, by norm_num, by norm_num, by norm_num⟩
private theorem exists_718 (hnex : 718 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 718 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨7, 4261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 (hnex : 719 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 719 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨17, 4027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 (hnex : 720 ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * 720 + 2 = p ^ 2 + q := by
  have _ := hnex; exact ⟨5, 4297, by norm_num, by norm_num, by norm_num⟩

private theorem block_571_595 (n : ℕ) (hlo : 571 ≤ n) (hhi : n ≤ 595) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  interval_cases n
  · exact exists_571 h0
  · exact exists_572 h0
  · exact exists_573 h0
  · exact exists_574 h0
  · exact exists_575 h0
  · exact exists_576 h0
  · exact exists_577 h0
  · exact exists_578 h0
  · exact exists_579 h0
  · exact exists_580 h0
  · exact exists_581 h0
  · exact exists_582 h0
  · exact exists_583 h0
  · exact exists_584 h0
  · exact exists_585 h0
  · exact exists_586 h0
  · exact exists_587 h0
  · exact exists_588 h0
  · exact exists_589 h0
  · exact exists_590 h0
  · exact exists_591 h0
  · exact exists_592 h0
  · exact exists_593 h0
  · exact exists_594 h0
  · exact exists_595 h0
private theorem block_596_620 (n : ℕ) (hlo : 596 ≤ n) (hhi : n ≤ 620) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  interval_cases n
  · exact exists_596 h0
  · exact exists_597 h0
  · exact exists_598 h0
  · exact exists_599 h0
  · exact exists_600 h0
  · exact exists_601 h0
  · exact exists_602 h0
  · exact exists_603 h0
  · exact exists_604 h0
  · exact exists_605 h0
  · exact exists_606 h0
  · exact exists_607 h0
  · exact exists_608 h0
  · exact exists_609 h0
  · exact exists_610 h0
  · exact exists_611 h0
  · exact exists_612 h0
  · exact exists_613 h0
  · exact exists_614 h0
  · exact exists_615 h0
  · exact exists_616 h0
  · exact exists_617 h0
  · exact exists_618 h0
  · exact exists_619 h0
  · exact exists_620 h0
private theorem block_621_645 (n : ℕ) (hlo : 621 ≤ n) (hhi : n ≤ 645) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  interval_cases n
  · exact exists_621 h0
  · exact exists_622 h0
  · exact exists_623 h0
  · exact exists_624 h0
  · exact exists_625 h0
  · exact exists_626 h0
  · exact exists_627 h0
  · exact exists_628 h0
  · exact exists_629 h0
  · exact exists_630 h0
  · exact exists_631 h0
  · exact exists_632 h0
  · exact exists_633 h0
  · exact exists_634 h0
  · exact exists_635 h0
  · exact exists_636 h0
  · exact exists_637 h0
  · exact exists_638 h0
  · exact exists_639 h0
  · exact exists_640 h0
  · exact exists_641 h0
  · exact exists_642 h0
  · exact exists_643 h0
  · exact exists_644 h0
  · exact exists_645 h0
private theorem block_646_670 (n : ℕ) (hlo : 646 ≤ n) (hhi : n ≤ 670) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  interval_cases n
  · exact exists_646 h0
  · exact exists_647 h0
  · exact exists_648 h0
  · exact exists_649 h0
  · exact exists_650 h0
  · exact exists_651 h0
  · exact exists_652 h0
  · exact exists_653 h0
  · exact exists_654 h0
  · exact exists_655 h0
  · exact exists_656 h0
  · exact exists_657 h0
  · exact exists_658 h0
  · exact exists_659 h0
  · exact exists_660 h0
  · exact exists_661 h0
  · exact exists_662 h0
  · exact exists_663 h0
  · exact exists_664 h0
  · exact exists_665 h0
  · exact exists_666 h0
  · exact exists_667 h0
  · exact exists_668 h0
  · exact exists_669 h0
  · exact exists_670 h0
private theorem block_671_695 (n : ℕ) (hlo : 671 ≤ n) (hhi : n ≤ 695) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  interval_cases n
  · exact exists_671 h0
  · exact exists_672 h0
  · exact exists_673 h0
  · exact exists_674 h0
  · exact exists_675 h0
  · exact exists_676 h0
  · exact exists_677 h0
  · exact exists_678 h0
  · exact exists_679 h0
  · exact exists_680 h0
  · exact exists_681 h0
  · exact exists_682 h0
  · exact exists_683 h0
  · exact exists_684 h0
  · exact exists_685 h0
  · exact exists_686 h0
  · exact exists_687 h0
  · exact exists_688 h0
  · exact exists_689 h0
  · exact exists_690 h0
  · exact exists_691 h0
  · exact exists_692 h0
  · exact exists_693 h0
  · exact exists_694 h0
  · exact exists_695 h0
private theorem block_696_720 (n : ℕ) (hlo : 696 ≤ n) (hhi : n ≤ 720) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  interval_cases n
  · exact exists_696 h0
  · exact exists_697 h0
  · exact exists_698 h0
  · exact exists_699 h0
  · exact exists_700 h0
  · exact exists_701 h0
  · exact exists_702 h0
  · exact exists_703 h0
  · exact exists_704 h0
  · exact exists_705 h0
  · exact exists_706 h0
  · exact exists_707 h0
  · exact exists_708 h0
  · exact exists_709 h0
  · exact exists_710 h0
  · exact exists_711 h0
  · exact exists_712 h0
  · exact exists_713 h0
  · exact exists_714 h0
  · exact exists_715 h0
  · exact exists_716 h0
  · exact exists_717 h0
  · exact exists_718 h0
  · exact exists_719 h0
  · exact exists_720 h0

private theorem of_range (n : ℕ) (hlo : 571 ≤ n) (hN : n ≤ 720) (h0 : n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q := by
  rcases Nat.lt_or_ge n 596 with h596 | h596
  · exact block_571_595 n hlo (Nat.lt_succ_iff.mp h596) h0
  rcases Nat.lt_or_ge n 621 with h621 | h621
  · exact block_596_620 n h596 (Nat.lt_succ_iff.mp h621) h0
  rcases Nat.lt_or_ge n 646 with h646 | h646
  · exact block_621_645 n h621 (Nat.lt_succ_iff.mp h646) h0
  rcases Nat.lt_or_ge n 671 with h671 | h671
  · exact block_646_670 n h646 (Nat.lt_succ_iff.mp h671) h0
  rcases Nat.lt_or_ge n 696 with h696 | h696
  · exact block_671_695 n h671 (Nat.lt_succ_iff.mp h696) h0
  exact block_696_720 n h696 hN h0

def H1 : Prop := ∀ n : ℕ, 570 < n → n ≤ 720 → n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q

def H2 : Prop := ∀ n : ℕ, 720 < n → n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ) → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 6 * n + 2 = p ^ 2 + q

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 571 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a258140_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 720
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a258140_R1_H1_R1_H2_R1_H2_R1_H2_R1
