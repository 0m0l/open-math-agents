import OMAReductions.R_oeis_a306606_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306606.R1.H2.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a306606_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a306606

private theorem exists_601 (h0 : 0 < 601) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (601 : ℤ) :=
  ⟨3, 4, (4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_602 (h0 : 0 < 602) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (602 : ℤ) :=
  ⟨3, 6, (3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_603 (h0 : 0 < 603) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (603 : ℤ) :=
  ⟨2, 4, (-2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_604 (h0 : 0 < 604) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (604 : ℤ) :=
  ⟨1, 2, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_605 (h0 : 0 < 605) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (605 : ℤ) :=
  ⟨11, 0, (4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_606 (h0 : 0 < 606) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (606 : ℤ) :=
  ⟨6, 3, (4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_607 (h0 : 0 < 607) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (607 : ℤ) :=
  ⟨2, 2, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_608 (h0 : 0 < 608) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (608 : ℤ) :=
  ⟨3, 4, (-2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_609 (h0 : 0 < 609) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (609 : ℤ) :=
  ⟨4, 6, (3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_610 (h0 : 0 < 610) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (610 : ℤ) :=
  ⟨4, 0, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_611 (h0 : 0 < 611) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (611 : ℤ) :=
  ⟨4, 1, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_612 (h0 : 0 < 612) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (612 : ℤ) :=
  ⟨3, 2, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_613 (h0 : 0 < 613) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (613 : ℤ) :=
  ⟨5, 6, (-2 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_614 (h0 : 0 < 614) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (614 : ℤ) :=
  ⟨1, 4, (-3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_615 (h0 : 0 < 615) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (615 : ℤ) :=
  ⟨4, 4, (-2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_616 (h0 : 0 < 616) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (616 : ℤ) :=
  ⟨5, 2, (4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_617 (h0 : 0 < 617) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (617 : ℤ) :=
  ⟨2, 4, (-3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_618 (h0 : 0 < 618) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (618 : ℤ) :=
  ⟨5, 6, (3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_619 (h0 : 0 < 619) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (619 : ℤ) :=
  ⟨1, 3, (4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_620 (h0 : 0 < 620) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (620 : ℤ) :=
  ⟨5, 1, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_621 (h0 : 0 < 621) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (621 : ℤ) :=
  ⟨6, 6, (3 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_622 (h0 : 0 < 622) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (622 : ℤ) :=
  ⟨2, 3, (4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_623 (h0 : 0 < 623) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (623 : ℤ) :=
  ⟨6, 6, (3 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_624 (h0 : 0 < 624) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (624 : ℤ) :=
  ⟨5, 4, (-2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_625 (h0 : 0 < 625) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (625 : ℤ) :=
  ⟨16, 5, (3 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_626 (h0 : 0 < 626) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (626 : ℤ) :=
  ⟨8, 5, (-2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_627 (h0 : 0 < 627) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (627 : ℤ) :=
  ⟨3, 3, (4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_628 (h0 : 0 < 628) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (628 : ℤ) :=
  ⟨5, 2, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_629 (h0 : 0 < 629) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (629 : ℤ) :=
  ⟨4, 4, (-3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_630 (h0 : 0 < 630) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (630 : ℤ) :=
  ⟨6, 0, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_631 (h0 : 0 < 631) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (631 : ℤ) :=
  ⟨1, 3, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_632 (h0 : 0 < 632) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (632 : ℤ) :=
  ⟨7, 1, (4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_633 (h0 : 0 < 633) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (633 : ℤ) :=
  ⟨7, 4, (4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_634 (h0 : 0 < 634) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (634 : ℤ) :=
  ⟨2, 3, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_635 (h0 : 0 < 635) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (635 : ℤ) :=
  ⟨1, 4, (4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_636 (h0 : 0 < 636) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (636 : ℤ) :=
  ⟨1, 6, (3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_637 (h0 : 0 < 637) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (637 : ℤ) :=
  ⟨7, 6, (-2 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_638 (h0 : 0 < 638) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (638 : ℤ) :=
  ⟨2, 4, (4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_639 (h0 : 0 < 639) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (639 : ℤ) :=
  ⟨2, 6, (3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_640 (h0 : 0 < 640) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (640 : ℤ) :=
  ⟨7, 2, (4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_641 (h0 : 0 < 641) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (641 : ℤ) :=
  ⟨7, 4, (4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_642 (h0 : 0 < 642) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (642 : ℤ) :=
  ⟨7, 6, (3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_643 (h0 : 0 < 643) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (643 : ℤ) :=
  ⟨3, 4, (4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_644 (h0 : 0 < 644) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (644 : ℤ) :=
  ⟨3, 6, (3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_645 (h0 : 0 < 645) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (645 : ℤ) :=
  ⟨9, 6, (2 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_646 (h0 : 0 < 646) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (646 : ℤ) :=
  ⟨4, 3, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_647 (h0 : 0 < 647) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (647 : ℤ) :=
  ⟨8, 1, (4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_648 (h0 : 0 < 648) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (648 : ℤ) :=
  ⟨7, 4, (-2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_649 (h0 : 0 < 649) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (649 : ℤ) :=
  ⟨6, 4, (-3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_650 (h0 : 0 < 650) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (650 : ℤ) :=
  ⟨4, 4, (4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_651 (h0 : 0 < 651) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (651 : ℤ) :=
  ⟨4, 6, (3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_652 (h0 : 0 < 652) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (652 : ℤ) :=
  ⟨7, 2, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_653 (h0 : 0 < 653) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (653 : ℤ) :=
  ⟨11, 4, (3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_654 (h0 : 0 < 654) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (654 : ℤ) :=
  ⟨6, 3, (4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_655 (h0 : 0 < 655) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (655 : ℤ) :=
  ⟨5, 3, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_656 (h0 : 0 < 656) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (656 : ℤ) :=
  ⟨8, 4, (4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_657 (h0 : 0 < 657) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (657 : ℤ) :=
  ⟨8, 6, (3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_658 (h0 : 0 < 658) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (658 : ℤ) :=
  ⟨1, 5, (3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_659 (h0 : 0 < 659) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (659 : ℤ) :=
  ⟨5, 4, (4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_660 (h0 : 0 < 660) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (660 : ℤ) :=
  ⟨5, 6, (3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_661 (h0 : 0 < 661) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (661 : ℤ) :=
  ⟨2, 5, (3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_662 (h0 : 0 < 662) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (662 : ℤ) :=
  ⟨7, 4, (-3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_663 (h0 : 0 < 663) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (663 : ℤ) :=
  ⟨8, 4, (-2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_664 (h0 : 0 < 664) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (664 : ℤ) :=
  ⟨9, 1, (4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_665 (h0 : 0 < 665) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (665 : ℤ) :=
  ⟨9, 4, (4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_666 (h0 : 0 < 666) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (666 : ℤ) :=
  ⟨3, 5, (3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_667 (h0 : 0 < 667) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (667 : ℤ) :=
  ⟨1, 6, (-3 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_668 (h0 : 0 < 668) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (668 : ℤ) :=
  ⟨9, 6, (3 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_669 (h0 : 0 < 669) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (669 : ℤ) :=
  ⟨1, 6, (-3 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_670 (h0 : 0 < 670) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (670 : ℤ) :=
  ⟨2, 6, (-3 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_671 (h0 : 0 < 671) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (671 : ℤ) :=
  ⟨6, 6, (3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_672 (h0 : 0 < 672) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (672 : ℤ) :=
  ⟨2, 6, (-3 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_673 (h0 : 0 < 673) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (673 : ℤ) :=
  ⟨4, 5, (3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_674 (h0 : 0 < 674) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (674 : ℤ) :=
  ⟨9, 6, (3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_675 (h0 : 0 < 675) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (675 : ℤ) :=
  ⟨1, 6, (-3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_676 (h0 : 0 < 676) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (676 : ℤ) :=
  ⟨1, 0, (-3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_677 (h0 : 0 < 677) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (677 : ℤ) :=
  ⟨1, 0, (-4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_678 (h0 : 0 < 678) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (678 : ℤ) :=
  ⟨1, 1, (-4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_679 (h0 : 0 < 679) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (679 : ℤ) :=
  ⟨1, 0, (-4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_680 (h0 : 0 < 680) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (680 : ℤ) :=
  ⟨1, 1, (-4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_681 (h0 : 0 < 681) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (681 : ℤ) :=
  ⟨2, 1, (-4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_682 (h0 : 0 < 682) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (682 : ℤ) :=
  ⟨2, 0, (-4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_683 (h0 : 0 < 683) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (683 : ℤ) :=
  ⟨1, 4, (4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_684 (h0 : 0 < 684) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (684 : ℤ) :=
  ⟨1, 6, (3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_685 (h0 : 0 < 685) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (685 : ℤ) :=
  ⟨1, 0, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_686 (h0 : 0 < 686) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (686 : ℤ) :=
  ⟨1, 1, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_687 (h0 : 0 < 687) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (687 : ℤ) :=
  ⟨2, 6, (3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_688 (h0 : 0 < 688) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (688 : ℤ) :=
  ⟨1, 2, (-4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_689 (h0 : 0 < 689) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (689 : ℤ) :=
  ⟨2, 1, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_690 (h0 : 0 < 690) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (690 : ℤ) :=
  ⟨4, 6, (-3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_691 (h0 : 0 < 691) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (691 : ℤ) :=
  ⟨2, 2, (-4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_692 (h0 : 0 < 692) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (692 : ℤ) :=
  ⟨3, 6, (3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_693 (h0 : 0 < 693) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (693 : ℤ) :=
  ⟨3, 0, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_694 (h0 : 0 < 694) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (694 : ℤ) :=
  ⟨1, 2, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_695 (h0 : 0 < 695) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (695 : ℤ) :=
  ⟨1, 4, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_696 (h0 : 0 < 696) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (696 : ℤ) :=
  ⟨3, 2, (-4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_697 (h0 : 0 < 697) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (697 : ℤ) :=
  ⟨2, 2, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_698 (h0 : 0 < 698) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (698 : ℤ) :=
  ⟨2, 4, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_699 (h0 : 0 < 699) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (699 : ℤ) :=
  ⟨4, 6, (3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_700 (h0 : 0 < 700) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (700 : ℤ) :=
  ⟨4, 0, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_701 (h0 : 0 < 701) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (701 : ℤ) :=
  ⟨1, 5, (2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_702 (h0 : 0 < 702) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (702 : ℤ) :=
  ⟨3, 2, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_703 (h0 : 0 < 703) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (703 : ℤ) :=
  ⟨3, 4, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_704 (h0 : 0 < 704) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (704 : ℤ) :=
  ⟨2, 5, (2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_705 (h0 : 0 < 705) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (705 : ℤ) :=
  ⟨11, 4, (4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_706 (h0 : 0 < 706) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (706 : ℤ) :=
  ⟨7, 5, (3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_707 (h0 : 0 < 707) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (707 : ℤ) :=
  ⟨5, 4, (4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_708 (h0 : 0 < 708) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (708 : ℤ) :=
  ⟨5, 6, (3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_709 (h0 : 0 < 709) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (709 : ℤ) :=
  ⟨3, 5, (2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_710 (h0 : 0 < 710) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (710 : ℤ) :=
  ⟨1, 5, (4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_711 (h0 : 0 < 711) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (711 : ℤ) :=
  ⟨6, 0, (-3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_712 (h0 : 0 < 712) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (712 : ℤ) :=
  ⟨1, 3, (-3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_713 (h0 : 0 < 713) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (713 : ℤ) :=
  ⟨1, 3, (-4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_714 (h0 : 0 < 714) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (714 : ℤ) :=
  ⟨6, 0, (-4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_715 (h0 : 0 < 715) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (715 : ℤ) :=
  ⟨1, 3, (-4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_716 (h0 : 0 < 716) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (716 : ℤ) :=
  ⟨2, 3, (-4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_717 (h0 : 0 < 717) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (717 : ℤ) :=
  ⟨1, 6, (-3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_718 (h0 : 0 < 718) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (718 : ℤ) :=
  ⟨1, 5, (4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_719 (h0 : 0 < 719) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (719 : ℤ) :=
  ⟨5, 4, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_720 (h0 : 0 < 720) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (720 : ℤ) :=
  ⟨2, 6, (-3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_721 (h0 : 0 < 721) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (721 : ℤ) :=
  ⟨1, 3, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_722 (h0 : 0 < 722) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (722 : ℤ) :=
  ⟨16, 6, (2 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_723 (h0 : 0 < 723) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (723 : ℤ) :=
  ⟨3, 3, (-4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_724 (h0 : 0 < 724) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (724 : ℤ) :=
  ⟨2, 3, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_725 (h0 : 0 < 725) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (725 : ℤ) :=
  ⟨1, 5, (-2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_726 (h0 : 0 < 726) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (726 : ℤ) :=
  ⟨3, 5, (4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_727 (h0 : 0 < 727) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (727 : ℤ) :=
  ⟨1, 0, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_728 (h0 : 0 < 728) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (728 : ℤ) :=
  ⟨1, 1, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_729 (h0 : 0 < 729) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (729 : ℤ) :=
  ⟨3, 3, (-4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_730 (h0 : 0 < 730) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (730 : ℤ) :=
  ⟨1, 6, (0 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_731 (h0 : 0 < 731) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (731 : ℤ) :=
  ⟨1, 6, (1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_732 (h0 : 0 < 732) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (732 : ℤ) :=
  ⟨4, 6, (-3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_733 (h0 : 0 < 733) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (733 : ℤ) :=
  ⟨2, 6, (0 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_734 (h0 : 0 < 734) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (734 : ℤ) :=
  ⟨1, 6, (-1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_735 (h0 : 0 < 735) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (735 : ℤ) :=
  ⟨3, 0, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_736 (h0 : 0 < 736) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (736 : ℤ) :=
  ⟨1, 2, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_737 (h0 : 0 < 737) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (737 : ℤ) :=
  ⟨2, 6, (-1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_738 (h0 : 0 < 738) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (738 : ℤ) :=
  ⟨3, 6, (0 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_739 (h0 : 0 < 739) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (739 : ℤ) :=
  ⟨1, 5, (-3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_740 (h0 : 0 < 740) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (740 : ℤ) :=
  ⟨4, 5, (-2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_741 (h0 : 0 < 741) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (741 : ℤ) :=
  ⟨5, 6, (-3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_742 (h0 : 0 < 742) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (742 : ℤ) :=
  ⟨2, 5, (-3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_743 (h0 : 0 < 743) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (743 : ℤ) :=
  ⟨4, 1, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_744 (h0 : 0 < 744) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (744 : ℤ) :=
  ⟨3, 2, (-4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_745 (h0 : 0 < 745) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (745 : ℤ) :=
  ⟨4, 6, (0 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_746 (h0 : 0 < 746) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (746 : ℤ) :=
  ⟨4, 6, (1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_747 (h0 : 0 < 747) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (747 : ℤ) :=
  ⟨3, 5, (-3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_748 (h0 : 0 < 748) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (748 : ℤ) :=
  ⟨6, 3, (-4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_749 (h0 : 0 < 749) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (749 : ℤ) :=
  ⟨4, 6, (-1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_750 (h0 : 0 < 750) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (750 : ℤ) :=
  ⟨6, 3, (-4 : ℤ), (1 : ℤ), by norm_num, by decide⟩

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  interval_cases n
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
  · exact exists_621 h0
  · exact exists_622 h0
  · exact exists_623 h0
  · exact exists_624 h0
  · exact exists_625 h0
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  interval_cases n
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
  · exact exists_646 h0
  · exact exists_647 h0
  · exact exists_648 h0
  · exact exists_649 h0
  · exact exists_650 h0
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  interval_cases n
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
  · exact exists_671 h0
  · exact exists_672 h0
  · exact exists_673 h0
  · exact exists_674 h0
  · exact exists_675 h0
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  interval_cases n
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
  · exact exists_696 h0
  · exact exists_697 h0
  · exact exists_698 h0
  · exact exists_699 h0
  · exact exists_700 h0
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  interval_cases n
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
  · exact exists_721 h0
  · exact exists_722 h0
  · exact exists_723 h0
  · exact exists_724 h0
  · exact exists_725 h0
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  interval_cases n
  · exact exists_726 h0
  · exact exists_727 h0
  · exact exists_728 h0
  · exact exists_729 h0
  · exact exists_730 h0
  · exact exists_731 h0
  · exact exists_732 h0
  · exact exists_733 h0
  · exact exists_734 h0
  · exact exists_735 h0
  · exact exists_736 h0
  · exact exists_737 h0
  · exact exists_738 h0
  · exact exists_739 h0
  · exact exists_740 h0
  · exact exists_741 h0
  · exact exists_742 h0
  · exact exists_743 h0
  · exact exists_744 h0
  · exact exists_745 h0
  · exact exists_746 h0
  · exact exists_747 h0
  · exact exists_748 h0
  · exact exists_749 h0
  · exact exists_750 h0

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n hlo (Nat.lt_succ_iff.mp h626) h0
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651) h0
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676) h0
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701) h0
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726) h0
  exact block_726_750 n h726 hN h0

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → 0 < n → ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ)

def H2 : Prop := ∀ n : ℕ, 750 < n → 0 < n → ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a306606_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a306606_R1_H2_R1_H2_R1_H2_R1
