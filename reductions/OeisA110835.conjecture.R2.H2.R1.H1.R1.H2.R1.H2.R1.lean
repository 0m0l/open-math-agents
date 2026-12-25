import OMAReductions.R_OeisA110835_conjecture_R2_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of OeisA110835.conjecture.R2.H2.R1.H1.R1.H2.R1 at x = 800 (cases in [651, 800]). -/

namespace OMA.R_OeisA110835_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1

private theorem exists_651 : ∃ p : ℕ, p.Prime ∧ 651 < p ∧ p ≤ 651 + (651).sqrt + 3 + 3 * (2 * (651).sqrt + 3).sqrt := by
  refine ⟨653, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (651).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (651).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (651)])
  omega
private theorem exists_652 : ∃ p : ℕ, p.Prime ∧ 652 < p ∧ p ≤ 652 + (652).sqrt + 3 + 3 * (2 * (652).sqrt + 3).sqrt := by
  refine ⟨653, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (652).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (652).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (652)])
  omega
private theorem exists_653 : ∃ p : ℕ, p.Prime ∧ 653 < p ∧ p ≤ 653 + (653).sqrt + 3 + 3 * (2 * (653).sqrt + 3).sqrt := by
  refine ⟨659, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (653).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (653).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (653)])
  omega
private theorem exists_654 : ∃ p : ℕ, p.Prime ∧ 654 < p ∧ p ≤ 654 + (654).sqrt + 3 + 3 * (2 * (654).sqrt + 3).sqrt := by
  refine ⟨659, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (654).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (654).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (654)])
  omega
private theorem exists_655 : ∃ p : ℕ, p.Prime ∧ 655 < p ∧ p ≤ 655 + (655).sqrt + 3 + 3 * (2 * (655).sqrt + 3).sqrt := by
  refine ⟨659, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (655).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (655).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (655)])
  omega
private theorem exists_656 : ∃ p : ℕ, p.Prime ∧ 656 < p ∧ p ≤ 656 + (656).sqrt + 3 + 3 * (2 * (656).sqrt + 3).sqrt := by
  refine ⟨659, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (656).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (656).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (656)])
  omega
private theorem exists_657 : ∃ p : ℕ, p.Prime ∧ 657 < p ∧ p ≤ 657 + (657).sqrt + 3 + 3 * (2 * (657).sqrt + 3).sqrt := by
  refine ⟨659, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (657).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (657).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (657)])
  omega
private theorem exists_658 : ∃ p : ℕ, p.Prime ∧ 658 < p ∧ p ≤ 658 + (658).sqrt + 3 + 3 * (2 * (658).sqrt + 3).sqrt := by
  refine ⟨659, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (658).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (658).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (658)])
  omega
private theorem exists_659 : ∃ p : ℕ, p.Prime ∧ 659 < p ∧ p ≤ 659 + (659).sqrt + 3 + 3 * (2 * (659).sqrt + 3).sqrt := by
  refine ⟨661, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (659).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (659).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (659)])
  omega
private theorem exists_660 : ∃ p : ℕ, p.Prime ∧ 660 < p ∧ p ≤ 660 + (660).sqrt + 3 + 3 * (2 * (660).sqrt + 3).sqrt := by
  refine ⟨661, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (660).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (660).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (660)])
  omega
private theorem exists_661 : ∃ p : ℕ, p.Prime ∧ 661 < p ∧ p ≤ 661 + (661).sqrt + 3 + 3 * (2 * (661).sqrt + 3).sqrt := by
  refine ⟨673, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (661).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (661).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (661)])
  omega
private theorem exists_662 : ∃ p : ℕ, p.Prime ∧ 662 < p ∧ p ≤ 662 + (662).sqrt + 3 + 3 * (2 * (662).sqrt + 3).sqrt := by
  refine ⟨673, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (662).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (662).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (662)])
  omega
private theorem exists_663 : ∃ p : ℕ, p.Prime ∧ 663 < p ∧ p ≤ 663 + (663).sqrt + 3 + 3 * (2 * (663).sqrt + 3).sqrt := by
  refine ⟨673, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (663).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (663).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (663)])
  omega
private theorem exists_664 : ∃ p : ℕ, p.Prime ∧ 664 < p ∧ p ≤ 664 + (664).sqrt + 3 + 3 * (2 * (664).sqrt + 3).sqrt := by
  refine ⟨673, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (664).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (664).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (664)])
  omega
private theorem exists_665 : ∃ p : ℕ, p.Prime ∧ 665 < p ∧ p ≤ 665 + (665).sqrt + 3 + 3 * (2 * (665).sqrt + 3).sqrt := by
  refine ⟨673, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (665).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (665).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (665)])
  omega
private theorem exists_666 : ∃ p : ℕ, p.Prime ∧ 666 < p ∧ p ≤ 666 + (666).sqrt + 3 + 3 * (2 * (666).sqrt + 3).sqrt := by
  refine ⟨673, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (666).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (666).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (666)])
  omega
private theorem exists_667 : ∃ p : ℕ, p.Prime ∧ 667 < p ∧ p ≤ 667 + (667).sqrt + 3 + 3 * (2 * (667).sqrt + 3).sqrt := by
  refine ⟨673, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (667).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (667).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (667)])
  omega
private theorem exists_668 : ∃ p : ℕ, p.Prime ∧ 668 < p ∧ p ≤ 668 + (668).sqrt + 3 + 3 * (2 * (668).sqrt + 3).sqrt := by
  refine ⟨673, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (668).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (668).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (668)])
  omega
private theorem exists_669 : ∃ p : ℕ, p.Prime ∧ 669 < p ∧ p ≤ 669 + (669).sqrt + 3 + 3 * (2 * (669).sqrt + 3).sqrt := by
  refine ⟨673, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (669).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (669).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (669)])
  omega
private theorem exists_670 : ∃ p : ℕ, p.Prime ∧ 670 < p ∧ p ≤ 670 + (670).sqrt + 3 + 3 * (2 * (670).sqrt + 3).sqrt := by
  refine ⟨673, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (670).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (670).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (670)])
  omega
private theorem exists_671 : ∃ p : ℕ, p.Prime ∧ 671 < p ∧ p ≤ 671 + (671).sqrt + 3 + 3 * (2 * (671).sqrt + 3).sqrt := by
  refine ⟨673, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (671).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (671).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (671)])
  omega
private theorem exists_672 : ∃ p : ℕ, p.Prime ∧ 672 < p ∧ p ≤ 672 + (672).sqrt + 3 + 3 * (2 * (672).sqrt + 3).sqrt := by
  refine ⟨673, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (672).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (672).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (672)])
  omega
private theorem exists_673 : ∃ p : ℕ, p.Prime ∧ 673 < p ∧ p ≤ 673 + (673).sqrt + 3 + 3 * (2 * (673).sqrt + 3).sqrt := by
  refine ⟨677, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (673).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (673).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (673)])
  omega
private theorem exists_674 : ∃ p : ℕ, p.Prime ∧ 674 < p ∧ p ≤ 674 + (674).sqrt + 3 + 3 * (2 * (674).sqrt + 3).sqrt := by
  refine ⟨677, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (674).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (674).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (674)])
  omega
private theorem exists_675 : ∃ p : ℕ, p.Prime ∧ 675 < p ∧ p ≤ 675 + (675).sqrt + 3 + 3 * (2 * (675).sqrt + 3).sqrt := by
  refine ⟨677, by norm_num, by norm_num, ?_⟩
  have hs1 : 25 ≤ (675).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (675).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (675)])
  omega
private theorem exists_676 : ∃ p : ℕ, p.Prime ∧ 676 < p ∧ p ≤ 676 + (676).sqrt + 3 + 3 * (2 * (676).sqrt + 3).sqrt := by
  refine ⟨677, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (676).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (676).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (676)])
  omega
private theorem exists_677 : ∃ p : ℕ, p.Prime ∧ 677 < p ∧ p ≤ 677 + (677).sqrt + 3 + 3 * (2 * (677).sqrt + 3).sqrt := by
  refine ⟨683, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (677).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (677).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (677)])
  omega
private theorem exists_678 : ∃ p : ℕ, p.Prime ∧ 678 < p ∧ p ≤ 678 + (678).sqrt + 3 + 3 * (2 * (678).sqrt + 3).sqrt := by
  refine ⟨683, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (678).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (678).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (678)])
  omega
private theorem exists_679 : ∃ p : ℕ, p.Prime ∧ 679 < p ∧ p ≤ 679 + (679).sqrt + 3 + 3 * (2 * (679).sqrt + 3).sqrt := by
  refine ⟨683, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (679).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (679).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (679)])
  omega
private theorem exists_680 : ∃ p : ℕ, p.Prime ∧ 680 < p ∧ p ≤ 680 + (680).sqrt + 3 + 3 * (2 * (680).sqrt + 3).sqrt := by
  refine ⟨683, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (680).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (680).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (680)])
  omega
private theorem exists_681 : ∃ p : ℕ, p.Prime ∧ 681 < p ∧ p ≤ 681 + (681).sqrt + 3 + 3 * (2 * (681).sqrt + 3).sqrt := by
  refine ⟨683, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (681).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (681).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (681)])
  omega
private theorem exists_682 : ∃ p : ℕ, p.Prime ∧ 682 < p ∧ p ≤ 682 + (682).sqrt + 3 + 3 * (2 * (682).sqrt + 3).sqrt := by
  refine ⟨683, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (682).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (682).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (682)])
  omega
private theorem exists_683 : ∃ p : ℕ, p.Prime ∧ 683 < p ∧ p ≤ 683 + (683).sqrt + 3 + 3 * (2 * (683).sqrt + 3).sqrt := by
  refine ⟨691, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (683).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (683).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (683)])
  omega
private theorem exists_684 : ∃ p : ℕ, p.Prime ∧ 684 < p ∧ p ≤ 684 + (684).sqrt + 3 + 3 * (2 * (684).sqrt + 3).sqrt := by
  refine ⟨691, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (684).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (684).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (684)])
  omega
private theorem exists_685 : ∃ p : ℕ, p.Prime ∧ 685 < p ∧ p ≤ 685 + (685).sqrt + 3 + 3 * (2 * (685).sqrt + 3).sqrt := by
  refine ⟨691, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (685).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (685).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (685)])
  omega
private theorem exists_686 : ∃ p : ℕ, p.Prime ∧ 686 < p ∧ p ≤ 686 + (686).sqrt + 3 + 3 * (2 * (686).sqrt + 3).sqrt := by
  refine ⟨691, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (686).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (686).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (686)])
  omega
private theorem exists_687 : ∃ p : ℕ, p.Prime ∧ 687 < p ∧ p ≤ 687 + (687).sqrt + 3 + 3 * (2 * (687).sqrt + 3).sqrt := by
  refine ⟨691, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (687).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (687).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (687)])
  omega
private theorem exists_688 : ∃ p : ℕ, p.Prime ∧ 688 < p ∧ p ≤ 688 + (688).sqrt + 3 + 3 * (2 * (688).sqrt + 3).sqrt := by
  refine ⟨691, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (688).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (688).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (688)])
  omega
private theorem exists_689 : ∃ p : ℕ, p.Prime ∧ 689 < p ∧ p ≤ 689 + (689).sqrt + 3 + 3 * (2 * (689).sqrt + 3).sqrt := by
  refine ⟨691, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (689).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (689).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (689)])
  omega
private theorem exists_690 : ∃ p : ℕ, p.Prime ∧ 690 < p ∧ p ≤ 690 + (690).sqrt + 3 + 3 * (2 * (690).sqrt + 3).sqrt := by
  refine ⟨691, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (690).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (690).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (690)])
  omega
private theorem exists_691 : ∃ p : ℕ, p.Prime ∧ 691 < p ∧ p ≤ 691 + (691).sqrt + 3 + 3 * (2 * (691).sqrt + 3).sqrt := by
  refine ⟨701, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (691).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (691).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (691)])
  omega
private theorem exists_692 : ∃ p : ℕ, p.Prime ∧ 692 < p ∧ p ≤ 692 + (692).sqrt + 3 + 3 * (2 * (692).sqrt + 3).sqrt := by
  refine ⟨701, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (692).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (692).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (692)])
  omega
private theorem exists_693 : ∃ p : ℕ, p.Prime ∧ 693 < p ∧ p ≤ 693 + (693).sqrt + 3 + 3 * (2 * (693).sqrt + 3).sqrt := by
  refine ⟨701, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (693).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (693).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (693)])
  omega
private theorem exists_694 : ∃ p : ℕ, p.Prime ∧ 694 < p ∧ p ≤ 694 + (694).sqrt + 3 + 3 * (2 * (694).sqrt + 3).sqrt := by
  refine ⟨701, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (694).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (694).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (694)])
  omega
private theorem exists_695 : ∃ p : ℕ, p.Prime ∧ 695 < p ∧ p ≤ 695 + (695).sqrt + 3 + 3 * (2 * (695).sqrt + 3).sqrt := by
  refine ⟨701, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (695).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (695).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (695)])
  omega
private theorem exists_696 : ∃ p : ℕ, p.Prime ∧ 696 < p ∧ p ≤ 696 + (696).sqrt + 3 + 3 * (2 * (696).sqrt + 3).sqrt := by
  refine ⟨701, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (696).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (696).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (696)])
  omega
private theorem exists_697 : ∃ p : ℕ, p.Prime ∧ 697 < p ∧ p ≤ 697 + (697).sqrt + 3 + 3 * (2 * (697).sqrt + 3).sqrt := by
  refine ⟨701, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (697).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (697).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (697)])
  omega
private theorem exists_698 : ∃ p : ℕ, p.Prime ∧ 698 < p ∧ p ≤ 698 + (698).sqrt + 3 + 3 * (2 * (698).sqrt + 3).sqrt := by
  refine ⟨701, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (698).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (698).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (698)])
  omega
private theorem exists_699 : ∃ p : ℕ, p.Prime ∧ 699 < p ∧ p ≤ 699 + (699).sqrt + 3 + 3 * (2 * (699).sqrt + 3).sqrt := by
  refine ⟨701, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (699).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (699).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (699)])
  omega
private theorem exists_700 : ∃ p : ℕ, p.Prime ∧ 700 < p ∧ p ≤ 700 + (700).sqrt + 3 + 3 * (2 * (700).sqrt + 3).sqrt := by
  refine ⟨701, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (700).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (700).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (700)])
  omega
private theorem exists_701 : ∃ p : ℕ, p.Prime ∧ 701 < p ∧ p ≤ 701 + (701).sqrt + 3 + 3 * (2 * (701).sqrt + 3).sqrt := by
  refine ⟨709, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (701).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (701).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (701)])
  omega
private theorem exists_702 : ∃ p : ℕ, p.Prime ∧ 702 < p ∧ p ≤ 702 + (702).sqrt + 3 + 3 * (2 * (702).sqrt + 3).sqrt := by
  refine ⟨709, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (702).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (702).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (702)])
  omega
private theorem exists_703 : ∃ p : ℕ, p.Prime ∧ 703 < p ∧ p ≤ 703 + (703).sqrt + 3 + 3 * (2 * (703).sqrt + 3).sqrt := by
  refine ⟨709, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (703).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (703).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (703)])
  omega
private theorem exists_704 : ∃ p : ℕ, p.Prime ∧ 704 < p ∧ p ≤ 704 + (704).sqrt + 3 + 3 * (2 * (704).sqrt + 3).sqrt := by
  refine ⟨709, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (704).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (704).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (704)])
  omega
private theorem exists_705 : ∃ p : ℕ, p.Prime ∧ 705 < p ∧ p ≤ 705 + (705).sqrt + 3 + 3 * (2 * (705).sqrt + 3).sqrt := by
  refine ⟨709, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (705).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (705).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (705)])
  omega
private theorem exists_706 : ∃ p : ℕ, p.Prime ∧ 706 < p ∧ p ≤ 706 + (706).sqrt + 3 + 3 * (2 * (706).sqrt + 3).sqrt := by
  refine ⟨709, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (706).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (706).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (706)])
  omega
private theorem exists_707 : ∃ p : ℕ, p.Prime ∧ 707 < p ∧ p ≤ 707 + (707).sqrt + 3 + 3 * (2 * (707).sqrt + 3).sqrt := by
  refine ⟨709, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (707).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (707).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (707)])
  omega
private theorem exists_708 : ∃ p : ℕ, p.Prime ∧ 708 < p ∧ p ≤ 708 + (708).sqrt + 3 + 3 * (2 * (708).sqrt + 3).sqrt := by
  refine ⟨709, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (708).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (708).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (708)])
  omega
private theorem exists_709 : ∃ p : ℕ, p.Prime ∧ 709 < p ∧ p ≤ 709 + (709).sqrt + 3 + 3 * (2 * (709).sqrt + 3).sqrt := by
  refine ⟨719, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (709).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (709).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (709)])
  omega
private theorem exists_710 : ∃ p : ℕ, p.Prime ∧ 710 < p ∧ p ≤ 710 + (710).sqrt + 3 + 3 * (2 * (710).sqrt + 3).sqrt := by
  refine ⟨719, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (710).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (710).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (710)])
  omega
private theorem exists_711 : ∃ p : ℕ, p.Prime ∧ 711 < p ∧ p ≤ 711 + (711).sqrt + 3 + 3 * (2 * (711).sqrt + 3).sqrt := by
  refine ⟨719, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (711).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (711).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (711)])
  omega
private theorem exists_712 : ∃ p : ℕ, p.Prime ∧ 712 < p ∧ p ≤ 712 + (712).sqrt + 3 + 3 * (2 * (712).sqrt + 3).sqrt := by
  refine ⟨719, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (712).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (712).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (712)])
  omega
private theorem exists_713 : ∃ p : ℕ, p.Prime ∧ 713 < p ∧ p ≤ 713 + (713).sqrt + 3 + 3 * (2 * (713).sqrt + 3).sqrt := by
  refine ⟨719, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (713).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (713).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (713)])
  omega
private theorem exists_714 : ∃ p : ℕ, p.Prime ∧ 714 < p ∧ p ≤ 714 + (714).sqrt + 3 + 3 * (2 * (714).sqrt + 3).sqrt := by
  refine ⟨719, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (714).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (714).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (714)])
  omega
private theorem exists_715 : ∃ p : ℕ, p.Prime ∧ 715 < p ∧ p ≤ 715 + (715).sqrt + 3 + 3 * (2 * (715).sqrt + 3).sqrt := by
  refine ⟨719, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (715).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (715).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (715)])
  omega
private theorem exists_716 : ∃ p : ℕ, p.Prime ∧ 716 < p ∧ p ≤ 716 + (716).sqrt + 3 + 3 * (2 * (716).sqrt + 3).sqrt := by
  refine ⟨719, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (716).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (716).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (716)])
  omega
private theorem exists_717 : ∃ p : ℕ, p.Prime ∧ 717 < p ∧ p ≤ 717 + (717).sqrt + 3 + 3 * (2 * (717).sqrt + 3).sqrt := by
  refine ⟨719, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (717).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (717).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (717)])
  omega
private theorem exists_718 : ∃ p : ℕ, p.Prime ∧ 718 < p ∧ p ≤ 718 + (718).sqrt + 3 + 3 * (2 * (718).sqrt + 3).sqrt := by
  refine ⟨719, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (718).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (718).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (718)])
  omega
private theorem exists_719 : ∃ p : ℕ, p.Prime ∧ 719 < p ∧ p ≤ 719 + (719).sqrt + 3 + 3 * (2 * (719).sqrt + 3).sqrt := by
  refine ⟨727, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (719).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (719).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (719)])
  omega
private theorem exists_720 : ∃ p : ℕ, p.Prime ∧ 720 < p ∧ p ≤ 720 + (720).sqrt + 3 + 3 * (2 * (720).sqrt + 3).sqrt := by
  refine ⟨727, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (720).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (720).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (720)])
  omega
private theorem exists_721 : ∃ p : ℕ, p.Prime ∧ 721 < p ∧ p ≤ 721 + (721).sqrt + 3 + 3 * (2 * (721).sqrt + 3).sqrt := by
  refine ⟨727, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (721).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (721).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (721)])
  omega
private theorem exists_722 : ∃ p : ℕ, p.Prime ∧ 722 < p ∧ p ≤ 722 + (722).sqrt + 3 + 3 * (2 * (722).sqrt + 3).sqrt := by
  refine ⟨727, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (722).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (722).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (722)])
  omega
private theorem exists_723 : ∃ p : ℕ, p.Prime ∧ 723 < p ∧ p ≤ 723 + (723).sqrt + 3 + 3 * (2 * (723).sqrt + 3).sqrt := by
  refine ⟨727, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (723).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (723).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (723)])
  omega
private theorem exists_724 : ∃ p : ℕ, p.Prime ∧ 724 < p ∧ p ≤ 724 + (724).sqrt + 3 + 3 * (2 * (724).sqrt + 3).sqrt := by
  refine ⟨727, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (724).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (724).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (724)])
  omega
private theorem exists_725 : ∃ p : ℕ, p.Prime ∧ 725 < p ∧ p ≤ 725 + (725).sqrt + 3 + 3 * (2 * (725).sqrt + 3).sqrt := by
  refine ⟨727, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (725).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (725).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (725)])
  omega
private theorem exists_726 : ∃ p : ℕ, p.Prime ∧ 726 < p ∧ p ≤ 726 + (726).sqrt + 3 + 3 * (2 * (726).sqrt + 3).sqrt := by
  refine ⟨727, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (726).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (726).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (726)])
  omega
private theorem exists_727 : ∃ p : ℕ, p.Prime ∧ 727 < p ∧ p ≤ 727 + (727).sqrt + 3 + 3 * (2 * (727).sqrt + 3).sqrt := by
  refine ⟨733, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (727).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (727).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (727)])
  omega
private theorem exists_728 : ∃ p : ℕ, p.Prime ∧ 728 < p ∧ p ≤ 728 + (728).sqrt + 3 + 3 * (2 * (728).sqrt + 3).sqrt := by
  refine ⟨733, by norm_num, by norm_num, ?_⟩
  have hs1 : 26 ≤ (728).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (728).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (728)])
  omega
private theorem exists_729 : ∃ p : ℕ, p.Prime ∧ 729 < p ∧ p ≤ 729 + (729).sqrt + 3 + 3 * (2 * (729).sqrt + 3).sqrt := by
  refine ⟨733, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (729).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (729).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (729)])
  omega
private theorem exists_730 : ∃ p : ℕ, p.Prime ∧ 730 < p ∧ p ≤ 730 + (730).sqrt + 3 + 3 * (2 * (730).sqrt + 3).sqrt := by
  refine ⟨733, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (730).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (730).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (730)])
  omega
private theorem exists_731 : ∃ p : ℕ, p.Prime ∧ 731 < p ∧ p ≤ 731 + (731).sqrt + 3 + 3 * (2 * (731).sqrt + 3).sqrt := by
  refine ⟨733, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (731).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (731).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (731)])
  omega
private theorem exists_732 : ∃ p : ℕ, p.Prime ∧ 732 < p ∧ p ≤ 732 + (732).sqrt + 3 + 3 * (2 * (732).sqrt + 3).sqrt := by
  refine ⟨733, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (732).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (732).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (732)])
  omega
private theorem exists_733 : ∃ p : ℕ, p.Prime ∧ 733 < p ∧ p ≤ 733 + (733).sqrt + 3 + 3 * (2 * (733).sqrt + 3).sqrt := by
  refine ⟨739, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (733).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (733).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (733)])
  omega
private theorem exists_734 : ∃ p : ℕ, p.Prime ∧ 734 < p ∧ p ≤ 734 + (734).sqrt + 3 + 3 * (2 * (734).sqrt + 3).sqrt := by
  refine ⟨739, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (734).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (734).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (734)])
  omega
private theorem exists_735 : ∃ p : ℕ, p.Prime ∧ 735 < p ∧ p ≤ 735 + (735).sqrt + 3 + 3 * (2 * (735).sqrt + 3).sqrt := by
  refine ⟨739, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (735).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (735).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (735)])
  omega
private theorem exists_736 : ∃ p : ℕ, p.Prime ∧ 736 < p ∧ p ≤ 736 + (736).sqrt + 3 + 3 * (2 * (736).sqrt + 3).sqrt := by
  refine ⟨739, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (736).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (736).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (736)])
  omega
private theorem exists_737 : ∃ p : ℕ, p.Prime ∧ 737 < p ∧ p ≤ 737 + (737).sqrt + 3 + 3 * (2 * (737).sqrt + 3).sqrt := by
  refine ⟨739, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (737).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (737).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (737)])
  omega
private theorem exists_738 : ∃ p : ℕ, p.Prime ∧ 738 < p ∧ p ≤ 738 + (738).sqrt + 3 + 3 * (2 * (738).sqrt + 3).sqrt := by
  refine ⟨739, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (738).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (738).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (738)])
  omega
private theorem exists_739 : ∃ p : ℕ, p.Prime ∧ 739 < p ∧ p ≤ 739 + (739).sqrt + 3 + 3 * (2 * (739).sqrt + 3).sqrt := by
  refine ⟨743, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (739).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (739).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (739)])
  omega
private theorem exists_740 : ∃ p : ℕ, p.Prime ∧ 740 < p ∧ p ≤ 740 + (740).sqrt + 3 + 3 * (2 * (740).sqrt + 3).sqrt := by
  refine ⟨743, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (740).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (740).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (740)])
  omega
private theorem exists_741 : ∃ p : ℕ, p.Prime ∧ 741 < p ∧ p ≤ 741 + (741).sqrt + 3 + 3 * (2 * (741).sqrt + 3).sqrt := by
  refine ⟨743, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (741).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (741).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (741)])
  omega
private theorem exists_742 : ∃ p : ℕ, p.Prime ∧ 742 < p ∧ p ≤ 742 + (742).sqrt + 3 + 3 * (2 * (742).sqrt + 3).sqrt := by
  refine ⟨743, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (742).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (742).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (742)])
  omega
private theorem exists_743 : ∃ p : ℕ, p.Prime ∧ 743 < p ∧ p ≤ 743 + (743).sqrt + 3 + 3 * (2 * (743).sqrt + 3).sqrt := by
  refine ⟨751, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (743).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (743).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (743)])
  omega
private theorem exists_744 : ∃ p : ℕ, p.Prime ∧ 744 < p ∧ p ≤ 744 + (744).sqrt + 3 + 3 * (2 * (744).sqrt + 3).sqrt := by
  refine ⟨751, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (744).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (744).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (744)])
  omega
private theorem exists_745 : ∃ p : ℕ, p.Prime ∧ 745 < p ∧ p ≤ 745 + (745).sqrt + 3 + 3 * (2 * (745).sqrt + 3).sqrt := by
  refine ⟨751, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (745).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (745).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (745)])
  omega
private theorem exists_746 : ∃ p : ℕ, p.Prime ∧ 746 < p ∧ p ≤ 746 + (746).sqrt + 3 + 3 * (2 * (746).sqrt + 3).sqrt := by
  refine ⟨751, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (746).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (746).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (746)])
  omega
private theorem exists_747 : ∃ p : ℕ, p.Prime ∧ 747 < p ∧ p ≤ 747 + (747).sqrt + 3 + 3 * (2 * (747).sqrt + 3).sqrt := by
  refine ⟨751, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (747).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (747).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (747)])
  omega
private theorem exists_748 : ∃ p : ℕ, p.Prime ∧ 748 < p ∧ p ≤ 748 + (748).sqrt + 3 + 3 * (2 * (748).sqrt + 3).sqrt := by
  refine ⟨751, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (748).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (748).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (748)])
  omega
private theorem exists_749 : ∃ p : ℕ, p.Prime ∧ 749 < p ∧ p ≤ 749 + (749).sqrt + 3 + 3 * (2 * (749).sqrt + 3).sqrt := by
  refine ⟨751, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (749).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (749).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (749)])
  omega
private theorem exists_750 : ∃ p : ℕ, p.Prime ∧ 750 < p ∧ p ≤ 750 + (750).sqrt + 3 + 3 * (2 * (750).sqrt + 3).sqrt := by
  refine ⟨751, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (750).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (750).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (750)])
  omega
private theorem exists_751 : ∃ p : ℕ, p.Prime ∧ 751 < p ∧ p ≤ 751 + (751).sqrt + 3 + 3 * (2 * (751).sqrt + 3).sqrt := by
  refine ⟨757, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (751).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (751).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (751)])
  omega
private theorem exists_752 : ∃ p : ℕ, p.Prime ∧ 752 < p ∧ p ≤ 752 + (752).sqrt + 3 + 3 * (2 * (752).sqrt + 3).sqrt := by
  refine ⟨757, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (752).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (752).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (752)])
  omega
private theorem exists_753 : ∃ p : ℕ, p.Prime ∧ 753 < p ∧ p ≤ 753 + (753).sqrt + 3 + 3 * (2 * (753).sqrt + 3).sqrt := by
  refine ⟨757, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (753).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (753).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (753)])
  omega
private theorem exists_754 : ∃ p : ℕ, p.Prime ∧ 754 < p ∧ p ≤ 754 + (754).sqrt + 3 + 3 * (2 * (754).sqrt + 3).sqrt := by
  refine ⟨757, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (754).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (754).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (754)])
  omega
private theorem exists_755 : ∃ p : ℕ, p.Prime ∧ 755 < p ∧ p ≤ 755 + (755).sqrt + 3 + 3 * (2 * (755).sqrt + 3).sqrt := by
  refine ⟨757, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (755).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (755).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (755)])
  omega
private theorem exists_756 : ∃ p : ℕ, p.Prime ∧ 756 < p ∧ p ≤ 756 + (756).sqrt + 3 + 3 * (2 * (756).sqrt + 3).sqrt := by
  refine ⟨757, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (756).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (756).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (756)])
  omega
private theorem exists_757 : ∃ p : ℕ, p.Prime ∧ 757 < p ∧ p ≤ 757 + (757).sqrt + 3 + 3 * (2 * (757).sqrt + 3).sqrt := by
  refine ⟨761, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (757).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (757).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (757)])
  omega
private theorem exists_758 : ∃ p : ℕ, p.Prime ∧ 758 < p ∧ p ≤ 758 + (758).sqrt + 3 + 3 * (2 * (758).sqrt + 3).sqrt := by
  refine ⟨761, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (758).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (758).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (758)])
  omega
private theorem exists_759 : ∃ p : ℕ, p.Prime ∧ 759 < p ∧ p ≤ 759 + (759).sqrt + 3 + 3 * (2 * (759).sqrt + 3).sqrt := by
  refine ⟨761, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (759).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (759).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (759)])
  omega
private theorem exists_760 : ∃ p : ℕ, p.Prime ∧ 760 < p ∧ p ≤ 760 + (760).sqrt + 3 + 3 * (2 * (760).sqrt + 3).sqrt := by
  refine ⟨761, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (760).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (760).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (760)])
  omega
private theorem exists_761 : ∃ p : ℕ, p.Prime ∧ 761 < p ∧ p ≤ 761 + (761).sqrt + 3 + 3 * (2 * (761).sqrt + 3).sqrt := by
  refine ⟨769, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (761).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (761).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (761)])
  omega
private theorem exists_762 : ∃ p : ℕ, p.Prime ∧ 762 < p ∧ p ≤ 762 + (762).sqrt + 3 + 3 * (2 * (762).sqrt + 3).sqrt := by
  refine ⟨769, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (762).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (762).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (762)])
  omega
private theorem exists_763 : ∃ p : ℕ, p.Prime ∧ 763 < p ∧ p ≤ 763 + (763).sqrt + 3 + 3 * (2 * (763).sqrt + 3).sqrt := by
  refine ⟨769, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (763).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (763).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (763)])
  omega
private theorem exists_764 : ∃ p : ℕ, p.Prime ∧ 764 < p ∧ p ≤ 764 + (764).sqrt + 3 + 3 * (2 * (764).sqrt + 3).sqrt := by
  refine ⟨769, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (764).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (764).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (764)])
  omega
private theorem exists_765 : ∃ p : ℕ, p.Prime ∧ 765 < p ∧ p ≤ 765 + (765).sqrt + 3 + 3 * (2 * (765).sqrt + 3).sqrt := by
  refine ⟨769, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (765).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (765).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (765)])
  omega
private theorem exists_766 : ∃ p : ℕ, p.Prime ∧ 766 < p ∧ p ≤ 766 + (766).sqrt + 3 + 3 * (2 * (766).sqrt + 3).sqrt := by
  refine ⟨769, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (766).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (766).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (766)])
  omega
private theorem exists_767 : ∃ p : ℕ, p.Prime ∧ 767 < p ∧ p ≤ 767 + (767).sqrt + 3 + 3 * (2 * (767).sqrt + 3).sqrt := by
  refine ⟨769, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (767).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (767).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (767)])
  omega
private theorem exists_768 : ∃ p : ℕ, p.Prime ∧ 768 < p ∧ p ≤ 768 + (768).sqrt + 3 + 3 * (2 * (768).sqrt + 3).sqrt := by
  refine ⟨769, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (768).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (768).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (768)])
  omega
private theorem exists_769 : ∃ p : ℕ, p.Prime ∧ 769 < p ∧ p ≤ 769 + (769).sqrt + 3 + 3 * (2 * (769).sqrt + 3).sqrt := by
  refine ⟨773, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (769).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (769).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (769)])
  omega
private theorem exists_770 : ∃ p : ℕ, p.Prime ∧ 770 < p ∧ p ≤ 770 + (770).sqrt + 3 + 3 * (2 * (770).sqrt + 3).sqrt := by
  refine ⟨773, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (770).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (770).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (770)])
  omega
private theorem exists_771 : ∃ p : ℕ, p.Prime ∧ 771 < p ∧ p ≤ 771 + (771).sqrt + 3 + 3 * (2 * (771).sqrt + 3).sqrt := by
  refine ⟨773, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (771).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (771).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (771)])
  omega
private theorem exists_772 : ∃ p : ℕ, p.Prime ∧ 772 < p ∧ p ≤ 772 + (772).sqrt + 3 + 3 * (2 * (772).sqrt + 3).sqrt := by
  refine ⟨773, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (772).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (772).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (772)])
  omega
private theorem exists_773 : ∃ p : ℕ, p.Prime ∧ 773 < p ∧ p ≤ 773 + (773).sqrt + 3 + 3 * (2 * (773).sqrt + 3).sqrt := by
  refine ⟨787, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (773).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (773).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (773)])
  omega
private theorem exists_774 : ∃ p : ℕ, p.Prime ∧ 774 < p ∧ p ≤ 774 + (774).sqrt + 3 + 3 * (2 * (774).sqrt + 3).sqrt := by
  refine ⟨787, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (774).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (774).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (774)])
  omega
private theorem exists_775 : ∃ p : ℕ, p.Prime ∧ 775 < p ∧ p ≤ 775 + (775).sqrt + 3 + 3 * (2 * (775).sqrt + 3).sqrt := by
  refine ⟨787, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (775).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (775).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (775)])
  omega
private theorem exists_776 : ∃ p : ℕ, p.Prime ∧ 776 < p ∧ p ≤ 776 + (776).sqrt + 3 + 3 * (2 * (776).sqrt + 3).sqrt := by
  refine ⟨787, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (776).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (776).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (776)])
  omega
private theorem exists_777 : ∃ p : ℕ, p.Prime ∧ 777 < p ∧ p ≤ 777 + (777).sqrt + 3 + 3 * (2 * (777).sqrt + 3).sqrt := by
  refine ⟨787, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (777).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (777).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (777)])
  omega
private theorem exists_778 : ∃ p : ℕ, p.Prime ∧ 778 < p ∧ p ≤ 778 + (778).sqrt + 3 + 3 * (2 * (778).sqrt + 3).sqrt := by
  refine ⟨787, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (778).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (778).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (778)])
  omega
private theorem exists_779 : ∃ p : ℕ, p.Prime ∧ 779 < p ∧ p ≤ 779 + (779).sqrt + 3 + 3 * (2 * (779).sqrt + 3).sqrt := by
  refine ⟨787, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (779).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (779).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (779)])
  omega
private theorem exists_780 : ∃ p : ℕ, p.Prime ∧ 780 < p ∧ p ≤ 780 + (780).sqrt + 3 + 3 * (2 * (780).sqrt + 3).sqrt := by
  refine ⟨787, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (780).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (780).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (780)])
  omega
private theorem exists_781 : ∃ p : ℕ, p.Prime ∧ 781 < p ∧ p ≤ 781 + (781).sqrt + 3 + 3 * (2 * (781).sqrt + 3).sqrt := by
  refine ⟨787, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (781).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (781).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (781)])
  omega
private theorem exists_782 : ∃ p : ℕ, p.Prime ∧ 782 < p ∧ p ≤ 782 + (782).sqrt + 3 + 3 * (2 * (782).sqrt + 3).sqrt := by
  refine ⟨787, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (782).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (782).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (782)])
  omega
private theorem exists_783 : ∃ p : ℕ, p.Prime ∧ 783 < p ∧ p ≤ 783 + (783).sqrt + 3 + 3 * (2 * (783).sqrt + 3).sqrt := by
  refine ⟨787, by norm_num, by norm_num, ?_⟩
  have hs1 : 27 ≤ (783).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (783).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (783)])
  omega
private theorem exists_784 : ∃ p : ℕ, p.Prime ∧ 784 < p ∧ p ≤ 784 + (784).sqrt + 3 + 3 * (2 * (784).sqrt + 3).sqrt := by
  refine ⟨787, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (784).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (784).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (784)])
  omega
private theorem exists_785 : ∃ p : ℕ, p.Prime ∧ 785 < p ∧ p ≤ 785 + (785).sqrt + 3 + 3 * (2 * (785).sqrt + 3).sqrt := by
  refine ⟨787, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (785).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (785).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (785)])
  omega
private theorem exists_786 : ∃ p : ℕ, p.Prime ∧ 786 < p ∧ p ≤ 786 + (786).sqrt + 3 + 3 * (2 * (786).sqrt + 3).sqrt := by
  refine ⟨787, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (786).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (786).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (786)])
  omega
private theorem exists_787 : ∃ p : ℕ, p.Prime ∧ 787 < p ∧ p ≤ 787 + (787).sqrt + 3 + 3 * (2 * (787).sqrt + 3).sqrt := by
  refine ⟨797, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (787).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (787).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (787)])
  omega
private theorem exists_788 : ∃ p : ℕ, p.Prime ∧ 788 < p ∧ p ≤ 788 + (788).sqrt + 3 + 3 * (2 * (788).sqrt + 3).sqrt := by
  refine ⟨797, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (788).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (788).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (788)])
  omega
private theorem exists_789 : ∃ p : ℕ, p.Prime ∧ 789 < p ∧ p ≤ 789 + (789).sqrt + 3 + 3 * (2 * (789).sqrt + 3).sqrt := by
  refine ⟨797, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (789).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (789).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (789)])
  omega
private theorem exists_790 : ∃ p : ℕ, p.Prime ∧ 790 < p ∧ p ≤ 790 + (790).sqrt + 3 + 3 * (2 * (790).sqrt + 3).sqrt := by
  refine ⟨797, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (790).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (790).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (790)])
  omega
private theorem exists_791 : ∃ p : ℕ, p.Prime ∧ 791 < p ∧ p ≤ 791 + (791).sqrt + 3 + 3 * (2 * (791).sqrt + 3).sqrt := by
  refine ⟨797, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (791).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (791).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (791)])
  omega
private theorem exists_792 : ∃ p : ℕ, p.Prime ∧ 792 < p ∧ p ≤ 792 + (792).sqrt + 3 + 3 * (2 * (792).sqrt + 3).sqrt := by
  refine ⟨797, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (792).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (792).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (792)])
  omega
private theorem exists_793 : ∃ p : ℕ, p.Prime ∧ 793 < p ∧ p ≤ 793 + (793).sqrt + 3 + 3 * (2 * (793).sqrt + 3).sqrt := by
  refine ⟨797, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (793).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (793).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (793)])
  omega
private theorem exists_794 : ∃ p : ℕ, p.Prime ∧ 794 < p ∧ p ≤ 794 + (794).sqrt + 3 + 3 * (2 * (794).sqrt + 3).sqrt := by
  refine ⟨797, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (794).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (794).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (794)])
  omega
private theorem exists_795 : ∃ p : ℕ, p.Prime ∧ 795 < p ∧ p ≤ 795 + (795).sqrt + 3 + 3 * (2 * (795).sqrt + 3).sqrt := by
  refine ⟨797, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (795).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (795).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (795)])
  omega
private theorem exists_796 : ∃ p : ℕ, p.Prime ∧ 796 < p ∧ p ≤ 796 + (796).sqrt + 3 + 3 * (2 * (796).sqrt + 3).sqrt := by
  refine ⟨797, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (796).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (796).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (796)])
  omega
private theorem exists_797 : ∃ p : ℕ, p.Prime ∧ 797 < p ∧ p ≤ 797 + (797).sqrt + 3 + 3 * (2 * (797).sqrt + 3).sqrt := by
  refine ⟨809, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (797).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (797).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (797)])
  omega
private theorem exists_798 : ∃ p : ℕ, p.Prime ∧ 798 < p ∧ p ≤ 798 + (798).sqrt + 3 + 3 * (2 * (798).sqrt + 3).sqrt := by
  refine ⟨809, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (798).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (798).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (798)])
  omega
private theorem exists_799 : ∃ p : ℕ, p.Prime ∧ 799 < p ∧ p ≤ 799 + (799).sqrt + 3 + 3 * (2 * (799).sqrt + 3).sqrt := by
  refine ⟨809, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (799).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (799).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (799)])
  omega
private theorem exists_800 : ∃ p : ℕ, p.Prime ∧ 800 < p ∧ p ≤ 800 + (800).sqrt + 3 + 3 * (2 * (800).sqrt + 3).sqrt := by
  refine ⟨809, by norm_num, by norm_num, ?_⟩
  have hs1 : 28 ≤ (800).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 7 ≤ (2 * (800).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (800)])
  omega

private theorem block_651_675 (x : ℕ) (hlo : 651 ≤ x) (hhi : x ≤ 675) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  interval_cases x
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
private theorem block_676_700 (x : ℕ) (hlo : 676 ≤ x) (hhi : x ≤ 700) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  interval_cases x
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
private theorem block_701_725 (x : ℕ) (hlo : 701 ≤ x) (hhi : x ≤ 725) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  interval_cases x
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
private theorem block_726_750 (x : ℕ) (hlo : 726 ≤ x) (hhi : x ≤ 750) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  interval_cases x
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
private theorem block_751_775 (x : ℕ) (hlo : 751 ≤ x) (hhi : x ≤ 775) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  interval_cases x
  · exact exists_751
  · exact exists_752
  · exact exists_753
  · exact exists_754
  · exact exists_755
  · exact exists_756
  · exact exists_757
  · exact exists_758
  · exact exists_759
  · exact exists_760
  · exact exists_761
  · exact exists_762
  · exact exists_763
  · exact exists_764
  · exact exists_765
  · exact exists_766
  · exact exists_767
  · exact exists_768
  · exact exists_769
  · exact exists_770
  · exact exists_771
  · exact exists_772
  · exact exists_773
  · exact exists_774
  · exact exists_775
private theorem block_776_800 (x : ℕ) (hlo : 776 ≤ x) (hhi : x ≤ 800) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  interval_cases x
  · exact exists_776
  · exact exists_777
  · exact exists_778
  · exact exists_779
  · exact exists_780
  · exact exists_781
  · exact exists_782
  · exact exists_783
  · exact exists_784
  · exact exists_785
  · exact exists_786
  · exact exists_787
  · exact exists_788
  · exact exists_789
  · exact exists_790
  · exact exists_791
  · exact exists_792
  · exact exists_793
  · exact exists_794
  · exact exists_795
  · exact exists_796
  · exact exists_797
  · exact exists_798
  · exact exists_799
  · exact exists_800

private theorem of_range (x : ℕ) (hlo : 651 ≤ x) (hN : x ≤ 800) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  rcases Nat.lt_or_ge x 676 with h676 | h676
  · exact block_651_675 x hlo (Nat.lt_succ_iff.mp h676)
  rcases Nat.lt_or_ge x 701 with h701 | h701
  · exact block_676_700 x h676 (Nat.lt_succ_iff.mp h701)
  rcases Nat.lt_or_ge x 726 with h726 | h726
  · exact block_701_725 x h701 (Nat.lt_succ_iff.mp h726)
  rcases Nat.lt_or_ge x 751 with h751 | h751
  · exact block_726_750 x h726 (Nat.lt_succ_iff.mp h751)
  rcases Nat.lt_or_ge x 776 with h776 | h776
  · exact block_751_775 x h751 (Nat.lt_succ_iff.mp h776)
  exact block_776_800 x h776 hN

def H1 : Prop := ∀ x : ℕ, 650 < x → x ≤ 800 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt

def H2 : Prop := ∀ x : ℕ, 800 < x → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt

theorem H1_holds : H1 := by
  intro x hlo hhi
  have hl : 651 ≤ x := by omega
  exact of_range x hl hhi

theorem main : H1 → H2 → OMA.R_OeisA110835_conjecture_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 x hlo
  by_cases hle : x ≤ 800
  · exact h1 x hlo hle
  · exact h2 x (by omega)

end OMA.R_OeisA110835_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1
