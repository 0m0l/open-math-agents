import OMAReductions.R_oeis_a241535_R1_H2_R1
import Mathlib

open OMA.S_oeis_a241535

/-
Every even n with 750 < n <= 770 is a sum of two semiprimes. Odd inputs in that
range are impossible. The leftover is the same claim for every n > 770.
-/

namespace OMA.R_oeis_a241535_R1_H2_R1_H2_R1

private theorem exists_751 (he : Even 751) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 751 = a + b :=
  absurd he (by decide)
private theorem exists_752 (he : Even 752) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 752 = a + b :=
  ⟨6, 746, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩,
    ⟨2, 373, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_753 (he : Even 753) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 753 = a + b :=
  absurd he (by decide)
private theorem exists_754 (he : Even 754) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 754 = a + b :=
  ⟨9, 745, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩,
    ⟨5, 149, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_755 (he : Even 755) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 755 = a + b :=
  absurd he (by decide)
private theorem exists_756 (he : Even 756) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 756 = a + b :=
  ⟨10, 746, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩,
    ⟨2, 373, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_757 (he : Even 757) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 757 = a + b :=
  absurd he (by decide)
private theorem exists_758 (he : Even 758) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 758 = a + b :=
  ⟨9, 749, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩,
    ⟨7, 107, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_759 (he : Even 759) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 759 = a + b :=
  absurd he (by decide)
private theorem exists_760 (he : Even 760) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 760 = a + b :=
  ⟨14, 746, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩,
    ⟨2, 373, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_761 (he : Even 761) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 761 = a + b :=
  absurd he (by decide)
private theorem exists_762 (he : Even 762) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 762 = a + b :=
  ⟨4, 758, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩,
    ⟨2, 379, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_763 (he : Even 763) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 763 = a + b :=
  absurd he (by decide)
private theorem exists_764 (he : Even 764) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 764 = a + b :=
  ⟨6, 758, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩,
    ⟨2, 379, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_765 (he : Even 765) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 765 = a + b :=
  absurd he (by decide)
private theorem exists_766 (he : Even 766) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 766 = a + b :=
  ⟨21, 745, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩,
    ⟨5, 149, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_767 (he : Even 767) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 767 = a + b :=
  absurd he (by decide)
private theorem exists_768 (he : Even 768) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 768 = a + b :=
  ⟨10, 758, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩,
    ⟨2, 379, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_769 (he : Even 769) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 769 = a + b :=
  absurd he (by decide)
private theorem exists_770 (he : Even 770) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 770 = a + b :=
  ⟨4, 766, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩,
    ⟨2, 383, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 750 < n) (hN : n ≤ 770) (he : Even n) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ n = a + b := by
  have h0 : 751 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_751 he
  · exact exists_752 he
  · exact exists_753 he
  · exact exists_754 he
  · exact exists_755 he
  · exact exists_756 he
  · exact exists_757 he
  · exact exists_758 he
  · exact exists_759 he
  · exact exists_760 he
  · exact exists_761 he
  · exact exists_762 he
  · exact exists_763 he
  · exact exists_764 he
  · exact exists_765 he
  · exact exists_766 he
  · exact exists_767 he
  · exact exists_768 he
  · exact exists_769 he
  · exact exists_770 he

def H1 : Prop :=
  ∀ n : ℕ, 750 < n → n ≤ 770 → IsSemiprime n → Even n → 22 < n →
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ n = a + b

def H2 : Prop :=
  ∀ n : ℕ, 770 < n → IsSemiprime n → Even n → 22 < n →
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ n = a + b

theorem H1_holds : H1 := by
  intro n hn hN _hs he _h22
  exact exists_of_range n hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a241535_R1_H2_R1.H2 := by
  intro h1 h2 n hgt hs he h22
  by_cases hle : n ≤ 770
  · exact h1 n hgt hle hs he h22
  · exact h2 n (Nat.lt_of_not_ge hle) hs he h22

end OMA.R_oeis_a241535_R1_H2_R1_H2_R1
